using LinearAlgebra

# Exact linear DAE fixtures: no symbolic package is required to exercise Pantelides.
mutable struct PreferenceStructure <: SSel.SystemStructure
    graph::BipartiteGraph{Int,Nothing}
    solvable_graph::BipartiteGraph{Int,Nothing}
    var_to_diff::DiffGraph
    eq_to_diff::DiffGraph
end
struct PreferenceState <: SSel.TransformationState{Int}
    structure::PreferenceStructure
    fullvars::Vector{Int}
    rows::Vector{Dict{Int,Int}}
end
function preference_state(rows, n, derivatives)
    g = BipartiteGraph(length(rows), n)
    for (i, row) in enumerate(rows), v in keys(row)
        add_edge!(g, i, v)
    end
    vd = DiffGraph(n)
    for (v, d) in derivatives
        add_edge!(vd, v, d)
    end
    PreferenceState(PreferenceStructure(g, deepcopy(g), vd, DiffGraph(length(rows))),
        collect(1:n), rows)
end
function SSel.var_derivative!(s::PreferenceState, v)
    d = SSel.var_derivative_graph!(s.structure, v)
    push!(s.fullvars, d)
    d
end
function SSel.eq_derivative!(s::PreferenceState, eq; kwargs...)
    row = Dict{Int,Int}()
    for (v, c) in s.rows[eq]
        d = s.structure.var_to_diff[v]
        d === nothing && (d = SSel.var_derivative!(s, v))
        row[d] = c
    end
    deq = SSel.eq_derivative_graph!(s.structure, eq)
    push!(s.rows, row)
    for v in keys(row)
        add_edge!(s.structure.graph, deq, v)
        add_edge!(s.structure.solvable_graph, deq, v)
    end
    deq
end

# Integrate the ODE obtained by treating selected derivatives as differential and
# solving the remaining square linear system at each RK4 stage. This checks actual
# reconstructed trajectories rather than just comparing selected variable names.
function preference_trajectory(s, result, n, initial)
    states = findall(x -> x isa SelectedState, collect(result.var_eq_matching))
    other = setdiff(1:length(s.fullvars), states)
    A = Float64[get(row, v, 0) for row in s.rows, v in 1:length(s.fullvars)]
    @test size(A, 1) == length(other)
    @test rank(A[:, other]) == length(other) # explicit ODE after algebraic elimination
    function reconstruct(u)
        values = zeros(length(s.fullvars))
        values[states] = u
        values[other] = A[:, other] \ (-A[:, states] * u)
        values
    end
    rhs(u) = reconstruct(u)[Int[s.structure.var_to_diff[v] for v in states]]
    u = initial[states]
    trajectory = [reconstruct(u)[1:n]]
    h = 0.01
    for _ in 1:100
        k1 = rhs(u); k2 = rhs(u + h/2*k1)
        k3 = rhs(u + h/2*k2); k4 = rhs(u + h*k3)
        u += h/6*(k1 + 2k2 + 2k3 + k4)
        push!(trajectory, reconstruct(u)[1:n])
    end
    reduce(hcat, trajectory)
end

@testset "Preferences preserve Pantelides differentiation budget" begin
    # All fixtures also have the unconstrained mode z' = -z, with solution exp(-t).
    # Index 1: x' = -x, y = x (the preferred algebraic copy has no derivative).
    # Index 2: x' = v, x = 0. Index 3: x' = v, v' = lambda, x = 0.
    fixtures = [
        (1, [Dict(2=>1, 1=>1), Dict(3=>1, 1=>-1), Dict(5=>1, 4=>1)],
            5, [(1,2), (4,5)], 3),
        (2, [Dict(2=>1, 3=>-1), Dict(1=>1), Dict(5=>1, 4=>1)],
            5, [(1,2), (4,5)], 3),
        (3, [Dict(2=>1, 3=>-1), Dict(4=>1, 5=>-1), Dict(1=>1), Dict(7=>1, 6=>1)],
            7, [(1,2), (3,4), (6,7)], 5)
    ]
    for (index, rows, n, derivatives, preferred) in fixtures
        baseline = preference_state(deepcopy(rows), n, derivatives)
        result, _ = SSel.dummy_derivative_graph!(baseline; state_priority = _ -> 0)
        nstates = count(x -> x isa SelectedState, result.var_eq_matching)
        ndiff = count(!isnothing, baseline.structure.eq_to_diff)
        @test nstates == (index == 1 ? 2 : 1)
        @test ndiff == (index == 1 ? 0 : index == 2 ? 1 : 3)
        initial = zeros(length(baseline.fullvars))
        initial[index == 3 ? 6 : 4] = 1
        index == 1 && (initial[1] = 1)
        reference = preference_trajectory(baseline, result, n, initial)
        @test reference[index == 3 ? 6 : 4, end] ≈ exp(-1) atol=1e-9
        for threshold in (1, 50, 51), numeric in (false, true)
            s = preference_state(deepcopy(rows), n, derivatives)
            jac(eqs, vars) = [get(s.rows[e], v, 0) for e in eqs, v in vars]
            r, _ = SSel.dummy_derivative_graph!(s, numeric ? jac : nothing;
                state_priority = v -> v == preferred ? 50 : 0,
                preferred_states_threshold = threshold)
            @test count(x -> x isa SelectedState, r.var_eq_matching) == nstates
            @test isequal(collect(s.structure.eq_to_diff), collect(baseline.structure.eq_to_diff))
            @test isequal(collect(s.structure.var_to_diff), collect(baseline.structure.var_to_diff))
            @test s.rows == baseline.rows
            @test preference_trajectory(s, r, n, initial) ≈ reference atol=1e-10
            # Full matching on the highest derivatives still exists.
            m = SSel.pantelides!(s)
            @test count(x -> x isa Int, m) == length(rows)
        end
    end
end

@testset "Rotated joint coordinates already reachable by Pantelides" begin
    # x'=v, v'=-x; q=x+y, q'=r; y is fixed. Differentiating the
    # joint constraint exposes y'=0 without differentiating either dynamics row.
    rows = [Dict(2=>1, 3=>-1), Dict(4=>1, 1=>1), Dict(5=>1, 1=>-1, 6=>-1),
        Dict(7=>1, 8=>-1), Dict(6=>1)]
    derivatives = [(1,2), (3,4), (5,7)]
    baseline = preference_state(deepcopy(rows), 8, derivatives)
    result, _ = SSel.dummy_derivative_graph!(baseline)
    initial = zeros(length(baseline.fullvars)); initial[1] = initial[5] = 1
    reference = preference_trajectory(baseline, result, 8, initial)
    @test reference[1,end] ≈ cos(1) atol=1e-9
    for threshold in (50, 51)
        s = preference_state(deepcopy(rows), 8, derivatives)
        r, _ = SSel.dummy_derivative_graph!(s; state_priority=v -> v == 5 ? 50 : 0,
            preferred_states_threshold=threshold)
        @test s.rows == baseline.rows
        @test count(x -> x isa SelectedState, r.var_eq_matching) == 2
        @test preference_trajectory(s, r, 8, initial) ≈ reference atol=1e-9
    end
end

@testset "State-select levels change block choices" begin
    # x' = -x, x + y = 0, y' = w; independent z' = -z activates blocks.
    rows = [Dict(2=>1, 1=>1), Dict(1=>1, 3=>1),
        Dict(4=>1, 5=>-1), Dict(7=>1, 6=>1)]
    for numeric in (false, true)
        for (px, py, expected) in ((0, 0, 3), (50, 0, 1), (100, 0, 1),
                (0, -50, 1), (-50, -100, 1), (-100, 0, 3),
                (-100, -50, 3), (50, 100, 3), (100, 50, 1))
            s = preference_state(deepcopy(rows), 7, [(1,2), (3,4), (6,7)])
            priority(v) = v == 6 ? 100 : v == 1 ? px : v == 3 ? py : 0
            jac(eqs, vars) = [get(s.rows[e], v, 0) for e in eqs, v in vars]
            r, extra = SSel.dummy_derivative_graph!(s, numeric ? jac : nothing;
                state_priority = priority, preferred_states_threshold = 50)
            @test findall(x -> x isa SelectedState, collect(r.var_eq_matching)) ==
                [expected, 6]
            # The other coordinate's highest derivative is the dummy column.
            @test first(extra.ddsummary.var_sccs[1]) == (expected == 1 ? 4 : 2)
        end
    end
end

@testset "Only eligible extended priorities activate blocks" begin
    rows = [Dict(2=>1, 1=>1), Dict(1=>1, 3=>1), Dict(4=>1, 5=>-1)]
    run(priority, cutoff) = begin
        s = preference_state(deepcopy(rows), 5, [(1,2), (3,4)])
        SSel.dummy_derivative_graph!(s; state_priority = priority,
            preferred_states_threshold = cutoff)
    end
    priority(v) = v == 3 ? 50 : 0
    baseline, default_extra = run(priority, nothing)
    active, active_extra = run(priority, 50)
    inactive, inactive_extra = run(priority, 51)
    @test findall(x -> x isa SelectedState, collect(baseline.var_eq_matching)) == [1]
    @test findall(x -> x isa SelectedState, collect(active.var_eq_matching)) == [3]
    @test active_extra.ddsummary.var_sccs != default_extra.ddsummary.var_sccs
    @test isequal(collect(inactive.var_eq_matching), collect(baseline.var_eq_matching))
    @test inactive_extra.ddsummary.var_sccs == default_extra.ddsummary.var_sccs
    for priority in (v -> v == 5 ? 50 : 0,
            v -> v == 2 ? 100 : v == 1 ? -100 : 0)
        a, ea = run(priority, nothing)
        b, eb = run(priority, 50)
        @test isequal(collect(a.var_eq_matching), collect(b.var_eq_matching))
        @test ea.ddsummary.var_sccs == eb.ddsummary.var_sccs
    end
end

@testset "Balanced affine promotion" begin
    # Copy; mass-spring relative displacement (offset changes only reconstruction);
    # and one row of a 3-4-5 orthogonal rotation of two oscillator positions.
    fixtures = [
        ([Dict(2=>1,1=>1), Dict(3=>1,1=>-1)], 3, [(1,2)], 3, [1.,-1.,1.]),
        ([Dict(2=>1,3=>-1), Dict(4=>1,1=>2), Dict(5=>1,1=>-1)],
            5, [(1,2),(3,4)], 5, [1.,0.,0.,-2.,1.]),
        ([Dict(2=>1,3=>-1), Dict(4=>1,1=>1),
          Dict(6=>1,7=>-1), Dict(8=>1,5=>1), Dict(9=>5,1=>-3,5=>-4)],
            9, [(1,2),(3,4),(5,6),(7,8)], 9, [1.,0.,0.,-1.,2.,0.,0.,-2.,2.2])
    ]
    for (rows,n,ds,p,init) in fixtures
        base = preference_state(deepcopy(rows), n, ds)
        br, _ = SSel.dummy_derivative_graph!(base)
        reference = preference_trajectory(base, br, n, init)
        s = preference_state(deepcopy(rows), n, ds)
        jac(eqs,vs) = [get(s.rows[e],v,0) for e in eqs,v in vs]
        r, _ = SSel.dummy_derivative_graph!(s,jac; state_priority=v->v==p ? 10 : 0,
            preferred_states_threshold=10, balanced_preferred_states=true)
        @test length(s.rows) == length(rows)+1
        @test length(s.fullvars) == n+1
        @test r.var_eq_matching[p] isa SelectedState
        @test count(x->x isa SelectedState,r.var_eq_matching) == count(x->x isa SelectedState,br.var_eq_matching)
        @test preference_trajectory(s,r,n,init) ≈ reference atol=1e-10
        # No certificate: conservative fallback, without mutating the structure.
        fallback = preference_state(deepcopy(rows), n, ds)
        SSel.dummy_derivative_graph!(fallback; state_priority=v->v==p ? 10 : 0,
            preferred_states_threshold=10, balanced_preferred_states=true)
        @test fallback.rows == rows
    end
end

@testset "Surplus is removed before prolongation" begin
    # An unrelated velocity state must not provide capacity to select two copies
    # of the same position. Higher priority wins even if its index is larger.
    rows = [Dict(2=>1,3=>-1), Dict(4=>1,1=>1),
        Dict(5=>1,1=>-1), Dict(6=>1,1=>-1)]
    s = preference_state(deepcopy(rows),6,[(1,2),(3,4)])
    jac(es,vs) = [get(s.rows[e],v,0) for e in es,v in vs]
    @test_logs (:info, r"Preferred variable 5 was not promoted: surplus") begin
        SSel.dummy_derivative_graph!(s,jac; state_priority=v->v==6 ? 20 : v==5 ? 10 : 0,
            preferred_states_threshold=10,balanced_preferred_states=true)
    end
    @test s.structure.var_to_diff[5] === nothing
    @test s.structure.var_to_diff[6] !== nothing
    @test length(s.rows) == length(rows)+1
end

@testset "Unpromoted preferences explain fallback" begin
    rows = [Dict(2=>1,1=>1),Dict(3=>1,4=>-1),Dict(4=>1)]
    s = preference_state(deepcopy(rows),4,[(1,2)])
    @test_logs (:info,r"Preferred variable 3 was not promoted: not differentiable") SSel.dummy_derivative_graph!(s;
        state_priority=v->v==3 ? 10 : 0,preferred_states_threshold=10,balanced_preferred_states=true)
    @test s.rows == rows
    s = preference_state([Dict(2=>1,1=>1),Dict(3=>1,1=>-1)],3,[(1,2)])
    @test_logs (:info,r"Preferred variable 3 was not promoted: not provably invertible") SSel.dummy_derivative_graph!(s;
        state_priority=v->v==3 ? 10 : 0,preferred_states_threshold=10,balanced_preferred_states=true)
    @test length(s.rows) == 2
end

@testset "Surplus includes hidden higher-index constraints" begin
    # x'=v, v'=lambda, x=0 leaves no freedom in v. The independent z mode
    # must not let the coordinate q=v survive the promotion guard.
    rows = [Dict(2=>1,3=>-1),Dict(4=>1,5=>-1),Dict(1=>1),
        Dict(7=>1,6=>1),Dict(8=>1,3=>-1)]
    s = preference_state(deepcopy(rows),8,[(1,2),(3,4),(6,7)])
    base = deepcopy(s)
    SSel.pantelides!(base)
    jac(es,vs) = [get(s.rows[e],v,0) for e in es,v in vs]
    @test_logs (:info,r"Preferred variable 8 was not promoted: surplus") SSel.dummy_derivative_graph!(s,jac;
        state_priority=v->v==8 ? 10 : 0,preferred_states_threshold=10,balanced_preferred_states=true)
    @test s.structure.var_to_diff[8] === nothing
    @test s.rows == base.rows
end

@testset "Certificate spectators consume structural freedom" begin
    rows = [Dict(2=>1,1=>1),Dict(4=>1,3=>1),
        Dict(5=>1,1=>-1,3=>-1),Dict(6=>1,1=>-1,3=>-1)]
    s = preference_state(deepcopy(rows),6,[(1,2),(3,4)])
    jac(es,vs) = [get(s.rows[e],v,0) for e in es,v in vs]
    @test_logs (:info,r"Preferred variable 5 was not promoted: surplus") SSel.dummy_derivative_graph!(s,jac;
        state_priority=v->v==6 ? 20 : v==5 ? 10 : 0,
        preferred_states_threshold=10,balanced_preferred_states=true)
    @test length(s.rows) == length(rows)+1
    @test s.structure.var_to_diff[5] === nothing
end

@testset "Structural backends default to unchecked mandatory promotion" begin
    rows = [Dict(2=>1,1=>1),Dict(3=>1,1=>-1)]
    s = preference_state(deepcopy(rows),3,[(1,2)])
    result = @test_logs (:warn,r"Always state chart for 3.*structural backend") SSel.dummy_derivative_graph!(s;
        state_priority=v->v==3 ? 100 : 0,preferred_states_threshold=50,balanced_preferred_states=true)
    @test result[1].var_eq_matching[3] isa SelectedState
    s = preference_state(deepcopy(rows),3,[(1,2)])
    @test_throws ArgumentError("This backend cannot generate state chart checks") SSel.dummy_derivative_graph!(s;
        state_priority=v->v==3 ? 100 : 0,preferred_states_threshold=50,balanced_preferred_states=true,check_state_charts=true)
end

@testset "Higher derivative sources explain non-promotion" begin
    rows = [Dict(3=>1,1=>1),Dict(5=>1,4=>1),Dict(6=>1,1=>-1,4=>-1)]
    s = preference_state(deepcopy(rows),6,[(1,2),(2,3),(4,5)])
    jac(es,vs) = [get(s.rows[e],v,0) for e in es,v in vs]
    @test_logs (:info,r"Preferred variable 6 was not promoted: not differentiable") SSel.dummy_derivative_graph!(s,jac;
        state_priority=v->v==6 ? 50 : 0,preferred_states_threshold=50,balanced_preferred_states=true)
    @test s.structure.var_to_diff[6] === nothing
    @test s.rows == rows
    s = preference_state(deepcopy(rows),6,[(1,2),(2,3),(4,5)])
    @test_throws r"Always variable 6 is not differentiable" SSel.dummy_derivative_graph!(s,jac;
        state_priority=v->v==6 ? 100 : 0,preferred_states_threshold=50,balanced_preferred_states=true)
end
