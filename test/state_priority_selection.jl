# Invariants of priority-driven dummy-derivative selection on exact linear DAEs.
# Adapted from the tests of JuliaComputing/StateSelection.jl#191.

using LinearAlgebra

mutable struct PreferenceStructure <: SSel.SystemStructure
    graph::BipartiteGraph{Int, Nothing}
    solvable_graph::BipartiteGraph{Int, Nothing}
    var_to_diff::SSel.DiffGraph
    eq_to_diff::SSel.DiffGraph
end
struct PreferenceState <: SSel.TransformationState{Int}
    structure::PreferenceStructure
    fullvars::Vector{Int}
    rows::Vector{Dict{Int, Int}}
end
function preference_state(rows, n, derivatives)
    g = BipartiteGraph(length(rows), n)
    for (i, row) in enumerate(rows), v in keys(row)
        add_edge!(g, i, v)
    end
    vd = SSel.DiffGraph(n)
    for (v, d) in derivatives
        add_edge!(vd, v, d)
    end
    PreferenceState(PreferenceStructure(g, deepcopy(g), vd, SSel.DiffGraph(length(rows))),
        collect(1:n), rows)
end
function SSel.var_derivative!(s::PreferenceState, v)
    d = SSel.var_derivative_graph!(s.structure, v)
    push!(s.fullvars, d)
    d
end
function SSel.eq_derivative!(s::PreferenceState, eq; kwargs...)
    row = Dict{Int, Int}()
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

selected_states(r) = findall(x -> x isa SSel.SelectedState, collect(r.var_eq_matching))

# Integrate the ODE obtained by treating the selected state variables as differential and
# solving the remaining square linear system at each stage of a fourth-order Runge-Kutta
# method, so that the reconstructed trajectories are compared rather than variable names.
function preference_trajectory(s, result, n, initial)
    states = selected_states(result)
    other = setdiff(1:length(s.fullvars), states)
    A = Float64[get(row, v, 0) for row in s.rows, v in 1:length(s.fullvars)]
    @test size(A, 1) == length(other)
    @test rank(A[:, other]) == length(other)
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
        k1 = rhs(u); k2 = rhs(u + h / 2 * k1)
        k3 = rhs(u + h / 2 * k2); k4 = rhs(u + h * k3)
        u += h / 6 * (k1 + 2k2 + 2k3 + k4)
        push!(trajectory, reconstruct(u)[1:n])
    end
    reduce(hcat, trajectory)
end

@testset "Priorities do not change the differentiation by Pantelides" begin
    # Each fixture also contains the independent mode z' = -z with solution exp(-t).
    # Index 1: x' = -x, y = x, with priority on y, which has no derivative.
    # Index 2: x' = v, x = 0. Index 3: x' = v, v' = λ, x = 0.
    fixtures = [
        (1, [Dict(2 => 1, 1 => 1), Dict(3 => 1, 1 => -1), Dict(5 => 1, 4 => 1)],
            5, [(1, 2), (4, 5)], 3),
        (2, [Dict(2 => 1, 3 => -1), Dict(1 => 1), Dict(5 => 1, 4 => 1)],
            5, [(1, 2), (4, 5)], 3),
        (3, [Dict(2 => 1, 3 => -1), Dict(4 => 1, 5 => -1), Dict(1 => 1), Dict(7 => 1, 6 => 1)],
            7, [(1, 2), (3, 4), (6, 7)], 5)
    ]
    for (index, rows, n, derivatives, preferred) in fixtures
        baseline = preference_state(deepcopy(rows), n, derivatives)
        result, _ = SSel.dummy_derivative_graph!(baseline; state_priority = _ -> 0)
        nstates = length(selected_states(result))
        ndiff = count(!isnothing, baseline.structure.eq_to_diff)
        @test nstates == (index == 1 ? 2 : 1)
        @test ndiff == (index == 1 ? 0 : index == 2 ? 1 : 3)
        initial = zeros(length(baseline.fullvars))
        initial[index == 3 ? 6 : 4] = 1
        index == 1 && (initial[1] = 1)
        reference = preference_trajectory(baseline, result, n, initial)
        @test reference[index == 3 ? 6 : 4, end] ≈ exp(-1) atol = 1e-9
        for p in (1, 50, 100), numeric in (false, true)
            s = preference_state(deepcopy(rows), n, derivatives)
            jac(eqs, vars) = [get(s.rows[e], v, 0) for e in eqs, v in vars]
            r, _ = SSel.dummy_derivative_graph!(s, numeric ? jac : nothing;
                state_priority = v -> v == preferred ? p : 0)
            @test length(selected_states(r)) == nstates
            @test isequal(collect(s.structure.eq_to_diff), collect(baseline.structure.eq_to_diff))
            @test isequal(collect(s.structure.var_to_diff), collect(baseline.structure.var_to_diff))
            @test s.rows == baseline.rows
            @test preference_trajectory(s, r, n, initial) ≈ reference atol = 1e-10
            m = SSel.pantelides!(s)
            @test count(x -> x isa Int, m) == length(rows)
        end
    end
end

@testset "Priority on a joint coordinate that Pantelides differentiates" begin
    # x' = v, v' = -x; q = x + y, q' = r; y = 0. The differentiated joint constraint
    # determines y' = 0 without differentiation of the dynamics equations.
    rows = [Dict(2 => 1, 3 => -1), Dict(4 => 1, 1 => 1), Dict(5 => 1, 1 => -1, 6 => -1),
        Dict(7 => 1, 8 => -1), Dict(6 => 1)]
    derivatives = [(1, 2), (3, 4), (5, 7)]
    baseline = preference_state(deepcopy(rows), 8, derivatives)
    result, _ = SSel.dummy_derivative_graph!(baseline)
    initial = zeros(length(baseline.fullvars)); initial[1] = initial[5] = 1
    reference = preference_trajectory(baseline, result, 8, initial)
    @test reference[1, end] ≈ cos(1) atol = 1e-9
    for numeric in (false, true)
        s = preference_state(deepcopy(rows), 8, derivatives)
        jac(eqs, vars) = [get(s.rows[e], v, 0) for e in eqs, v in vars]
        r, _ = SSel.dummy_derivative_graph!(s, numeric ? jac : nothing;
            state_priority = v -> v == 5 ? 50 : 0)
        @test s.rows == baseline.rows
        @test length(selected_states(r)) == 2
        @test preference_trajectory(s, r, 8, initial) ≈ reference atol = 1e-9
    end
end

@testset "The candidate of highest priority is selected" begin
    # x' = -x, x + y = 0, y' = w, and the independent mode z' = -z.
    # Variables: 1 x, 2 x', 3 y, 4 y', 5 w, 6 z, 7 z'.
    rows = [Dict(2 => 1, 1 => 1), Dict(1 => 1, 3 => 1),
        Dict(4 => 1, 5 => -1), Dict(7 => 1, 6 => 1)]
    # With equal priorities, the selection is the one obtained without priorities.
    s0 = preference_state(deepcopy(rows), 7, [(1, 2), (3, 4), (6, 7)])
    @test selected_states(first(SSel.dummy_derivative_graph!(s0))) == [1, 6]
    for numeric in (false, true)
        for (px, py, expected) in ((0, 0, 1), (50, 50, 1), (50, 0, 1), (100, 0, 1),
                (0, -50, 1), (-50, -100, 1), (-100, 0, 3),
                (-100, -50, 3), (50, 100, 3), (100, 50, 1))
            s = preference_state(deepcopy(rows), 7, [(1, 2), (3, 4), (6, 7)])
            priority(v) = v == 6 ? 100 : v == 1 ? px : v == 3 ? py : 0
            jac(eqs, vars) = [get(s.rows[e], v, 0) for e in eqs, v in vars]
            r, _ = SSel.dummy_derivative_graph!(s, numeric ? jac : nothing;
                state_priority = priority)
            @test selected_states(r) == [expected, 6]
        end
    end
end

@testset "Priorities of variables that are not candidates do not change the selection" begin
    # x' = -x, x + y = 0, y' = w. Variables: 1 x, 2 x', 3 y, 4 y', 5 w.
    rows = [Dict(2 => 1, 1 => 1), Dict(1 => 1, 3 => 1), Dict(4 => 1, 5 => -1)]
    function select(priority)
        s = preference_state(deepcopy(rows), 5, [(1, 2), (3, 4)])
        SSel.dummy_derivative_graph!(s; state_priority = priority)
    end
    baseline, _ = select(nothing)
    @test selected_states(baseline) == [1]
    @test selected_states(first(select(v -> v == 3 ? 50 : 0))) == [3]
    # A negative priority is lower than the default priority zero.
    @test selected_states(first(select(v -> v == 1 ? -100 : 0))) == [3]
    # The input w and the derivative x' are not candidates of the dummy-derivative
    # selection, the latter since the derivative chain of x is represented by x.
    for priority in (v -> v == 5 ? 50 : 0, v -> v == 2 ? 100 : 0)
        r, _ = select(priority)
        @test isequal(collect(r.var_eq_matching), collect(baseline.var_eq_matching))
    end
    # Integer and floating-point priorities select the same state variables.
    @test isequal(collect(first(select(v -> v == 3 ? 50.0 : 0.0)).var_eq_matching),
        collect(first(select(v -> v == 3 ? 50 : 0)).var_eq_matching))
end
