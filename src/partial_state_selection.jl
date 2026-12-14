using BipartiteGraphs: Unassigned, maximal_matching

function partial_state_selection_graph!(state::TransformationState)
    var_eq_matching = complete(pantelides!(state))
    complete!(state.structure)
    partial_state_selection_graph!(state.structure, var_eq_matching)
end

function ascend_dg(xs, dg, level)
    while level > 0
        xs = Int[dg[x] for x in xs]
        level -= 1
    end
    return xs
end

function ascend_dg_all(xs, dg, level, maxlevel)
    r = Int[]
    while true
        if level <= 0
            append!(r, xs)
        end
        maxlevel <= 0 && break
        xs = Int[dg[x] for x in xs if dg[x] !== nothing]
        level -= 1
        maxlevel -= 1
    end
    return r
end

struct DiffData
    varlevel::Vector{Int}
    inv_varlevel::Vector{Int}
    inv_eqlevel::Vector{Int}
end

function pss_graph_modia!(structure::SystemStructure, maximal_top_matching, diff_data::Union{Nothing, DiffData}=nothing)
    (; eq_to_diff, var_to_diff, graph, solvable_graph) = structure

    # var_eq_matching is a maximal matching on the top-differentiated variables.
    # Find Strongly connected components. Note that after pantelides, we expect
    # a balanced system, so a maximal matching should be possible.
    var_sccs::Vector{Union{Vector{Int}, Int}} = find_var_sccs(graph, maximal_top_matching)
    var_eq_matching = Matching{Union{Unassigned, SelectedState}}(ndsts(graph))
    for vars in var_sccs
        # TODO: We should have a way to not have the scc code look at unassigned vars.
        if length(vars) == 1 && maximal_top_matching[vars[1]] === unassigned
            continue
        end

        # Now proceed level by level from lowest to highest and tear the graph.
        eqs = [maximal_top_matching[var]
               for var in vars if maximal_top_matching[var] !== unassigned]
        isempty(eqs) && continue
        maxeqlevel = diff_data === nothing ? 0 : maximum(map(x -> diff_data.inv_eqlevel[x], eqs))
        maxvarlevel = level = diff_data === nothing ? 0 : maximum(map(x -> diff_data.inv_varlevel[x], vars))
        old_level_vars = ()
        ict = IncrementalCycleTracker(
            DiCMOBiGraph{true}(graph,
                complete(Matching(ndsts(graph)), nsrcs(graph))),
            dir = :in)

        while level >= 0
            to_tear_eqs_toplevel = level == 0 ? eqs : filter(eq -> diff_data.inv_eqlevel[eq] >= level, eqs)
            to_tear_eqs = ascend_dg(to_tear_eqs_toplevel, invview(eq_to_diff), level)

            to_tear_vars_toplevel = level == 0 ? vars : filter(var -> diff_data.inv_varlevel[var] >= level, vars)
            to_tear_vars = ascend_dg(to_tear_vars_toplevel, invview(var_to_diff), level)

            assigned_eqs = Int[]

            if old_level_vars !== ()
                # Inherit constraints from previous level.
                # TODO: Is this actually a good idea or do we want full freedom
                # to tear differently on each level? Does it make a difference
                # whether we're using heuristic or optimal tearing?
                removed_eqs = Int[]
                removed_vars = Int[]
                for var in old_level_vars
                    old_assign = var_eq_matching[var]
                    if isa(old_assign, SelectedState)
                        push!(removed_vars, var)
                        continue
                    elseif !isa(old_assign, Int) ||
                           ict.graph.matching[var_to_diff[var]] !== unassigned
                        continue
                    end
                    # Make sure the ict knows about this edge, so it doesn't accidentally introduce
                    # a cycle.
                    assgned_eq = eq_to_diff[old_assign]
                    ok = try_assign_eq!(ict, var_to_diff[var], assgned_eq)
                    @assert ok
                    var_eq_matching[var_to_diff[var]] = assgned_eq
                    push!(removed_eqs, eq_to_diff[ict.graph.matching[var]])
                    push!(removed_vars, var_to_diff[var])
                    push!(removed_vars, var)
                end
                to_tear_eqs = setdiff(to_tear_eqs, removed_eqs)
                to_tear_vars = setdiff(to_tear_vars, removed_vars)
            end
            tearEquations!(ict, solvable_graph.fadjlist, to_tear_eqs, BitSet(to_tear_vars),
                nothing)

            for var in to_tear_vars
                @assert var_eq_matching[var] === unassigned
                assgned_eq = ict.graph.matching[var]
                var_eq_matching[var] = assgned_eq
                isa(assgned_eq, Int) && push!(assigned_eqs, assgned_eq)
            end

            if level != 0
                remaining_vars = collect(v
                for v in to_tear_vars
                if var_eq_matching[v] === unassigned)
                if !isempty(remaining_vars)
                    remaining_eqs = setdiff(to_tear_eqs, assigned_eqs)
                    nlsolve_matching = maximal_matching(graph,
                        srcfilter=Base.Fix2(in, remaining_eqs),
                        dstfilter=Base.Fix2(in, remaining_vars))
                    for var in remaining_vars
                        if nlsolve_matching[var] === unassigned &&
                           var_eq_matching[var] === unassigned
                            var_eq_matching[var] = SelectedState()
                        end
                    end
                end
            end

            old_level_vars = to_tear_vars
            level -= 1
        end
    end
    return complete(var_eq_matching, nsrcs(graph))
end

function partial_state_selection_graph!(structure::SystemStructure, var_eq_matching)
    (; eq_to_diff, var_to_diff, graph, solvable_graph) = structure
    eq_to_diff = complete(eq_to_diff)

    inv_eqlevel = map(1:nsrcs(graph)) do eq
        level = 0
        while invview(eq_to_diff)[eq] !== nothing
            eq = invview(eq_to_diff)[eq]
            level += 1
        end
        level
    end

    varlevel = map(1:ndsts(graph)) do var
        graph_level = level = 0
        while var_to_diff[var] !== nothing
            var = var_to_diff[var]
            level += 1
            if !isempty(𝑑neighbors(graph, var))
                graph_level = level
            end
        end
        graph_level
    end

    inv_varlevel = map(1:ndsts(graph)) do var
        level = 0
        while invview(var_to_diff)[var] !== nothing
            var = invview(var_to_diff)[var]
            level += 1
        end
        level
    end

    var_eq_matching = pss_graph_modia!(structure,
        complete(var_eq_matching), DiffData(varlevel, inv_varlevel,
        inv_eqlevel))

    var_eq_matching
end

function dummy_derivative_graph!(state::TransformationState, jac = nothing;
        state_priority = nothing, log = Val(false), kwargs...)
    state.structure.solvable_graph === nothing && find_solvables!(state; kwargs...)
    complete!(state.structure)
    var_eq_matching = complete(pantelides!(state; kwargs...))
    # NOTE: `get_mm` must be queried after `pantelides!`, which extends the
    # linear subsystem matrix with differentiated rows (`eq_derivative!`).
    dummy_derivative_graph!(
        state.structure, var_eq_matching, jac, state_priority, log; mm = get_mm(state),
        has_known_variables = !isempty(known_variable_incidence(state)),
        known_derivatives = known_derivative_variables(state))
end

struct DummyDerivativeSummary
    var_sccs::Vector{Vector{Int}}
    state_priority::Vector{Vector{Float64}}
end

# Whether `var` is a candidate for a dummy derivative: a derivative of a variable that is
# present in the system.
is_dummy_candidate(structure::SystemStructure, diff_to_var, var::Int) =
    diff_to_var[var] !== nothing && is_present(structure, var)

"""
    $(TYPEDSIGNATURES)

Merge the SCCs of the Pantelides matching into the blocks on which dummy-derivative
selection must operate.

The Mattsson–Söderlind dummy-derivative selection problem is posed on the subproblem of
differentiated equations and their highest-derivative candidate variables. The SCCs of
the full matching can be strictly finer than the blocks of that subproblem: a
differentiated equation matched to a candidate in one SCC may be incident to candidate
variables in other SCCs. A common example is a twice-differentiated connection alias
`0 ~ D(D(x)) - D(D(y))` matched to `D(D(x))`, with `D(D(y))` belonging to a
kinematic-loop SCC: `D(D(x))` then sits in a singleton SCC where it is demoted
unconditionally, and a high `state_priority` on `x` cannot prevent it even though
demoting `D(D(y))` instead would be structurally valid (see issue #101). Selecting per
merged block restores the full selection freedom of the subproblem, and the
priority-sorted greedy selection inside `dummy_derivative_graph!` then maximizes the
total priority of the kept states.

The merge serves the priorities of the candidates only. The SCCs are therefore grouped
into the components connected by such equations, and a component is merged into one block
only if `state_priority`, a function of the index of a variable, assigns different
priorities to its candidates. If all candidates of a component have the same priority, or
`state_priority` is `nothing`, all its SCCs are kept separate, so that the selection is the
same as without the merge. A component is never merged in part: within the SCCs of the
matching, the selection of each SCC is independent of the others, which is not the case for
an arbitrary partition of a component. A component that contains one of
`known_derivatives`, the derivatives of known quantities, or whose equations are incident
to one, is merged regardless of the priorities: equations that constrain known quantities
can require the dummy derivative of a differentiated equation to be selected in another
SCC of the component.

Returns the merged list of variable blocks; SCCs without coupling are returned
unchanged (in particular the result is `===` the input when nothing merges).
"""
function merge_dummy_derivative_blocks(
        structure::SystemStructure, var_eq_matching, var_sccs::Vector{Vector{Int}},
        known_derivatives::BitSet = BitSet(); state_priority = nothing)
    state_priority === nothing && isempty(known_derivatives) && return var_sccs
    (; eq_to_diff, var_to_diff, graph) = structure
    diff_to_eq = invview(eq_to_diff)
    diff_to_var = invview(var_to_diff)

    # SCC index of every variable that is a dummy-derivative candidate of its SCC,
    # mirroring the candidate filter in `dummy_derivative_graph!`.
    scc_of_candidate = zeros(Int, ndsts(graph))
    for (i, vars) in enumerate(var_sccs), var in vars
        var_eq_matching[var] isa Int || continue
        is_dummy_candidate(structure, diff_to_var, var) || continue
        scc_of_candidate[var] = i
    end
    # With known quantities, a differentiated equation may be incident only to lower-order
    # derivatives of the candidates of another SCC, e.g. `D(q) ~ D(x)` obtained from
    # `x ~ q` with the input `q`, in which `D(q)` is not a candidate. Its dummy derivative
    # is selected among those lower-order derivatives, so the SCCs are merged as well.
    # Only equations incident to a known derivative couple SCCs through lower-order
    # derivatives.
    lower_order = BitSet()
    if !isempty(known_derivatives)
        for (i, vars) in enumerate(var_sccs), var in vars
            scc_of_candidate[var] == i || continue
            v = diff_to_var[var]
            while v !== nothing && is_dummy_candidate(structure, diff_to_var, v)
                if scc_of_candidate[v] == 0
                    scc_of_candidate[v] = i
                    push!(lower_order, v)
                end
                v = diff_to_var[v]
            end
        end
    end

    # Union-find over SCC indices, merging along differentiated equations that are
    # incident to candidate variables outside the SCC they are matched in.
    parent = collect(1:length(var_sccs))
    function root(i::Int)
        while parent[i] != i
            parent[i] = parent[parent[i]]
            i = parent[i]
        end
        i
    end
    merged_any = false
    for (i, vars) in enumerate(var_sccs), var in vars
        eq = var_eq_matching[var]
        eq isa Int || continue
        diff_to_eq[eq] === nothing && continue
        known_eq = !isempty(known_derivatives) &&
                   any(in(known_derivatives), 𝑠neighbors(graph, eq))
        for var2 in 𝑠neighbors(graph, eq)
            j = scc_of_candidate[var2]
            (j == 0 || j == i) && continue
            !known_eq && var2 in lower_order && continue
            ri = root(i)
            rj = root(j)
            ri == rj && continue
            # union by min keeps roots at the first SCC of each block, which
            # preserves the original SCC order in the output
            parent[max(ri, rj)] = min(ri, rj)
            merged_any = true
        end
    end
    merged_any || return var_sccs

    # A component is merged only if the priorities of its candidates differ or if it
    # involves a derivative of a known quantity.
    pmin = fill(Inf, length(var_sccs))
    pmax = fill(-Inf, length(var_sccs))
    if state_priority !== nothing
        for (i, vars) in enumerate(var_sccs), var in vars
            scc_of_candidate[var] == i || continue
            r = root(i)
            p = state_priority(var)
            pmin[r] = min(pmin[r], p)
            pmax[r] = max(pmax[r], p)
        end
    end
    for (i, vars) in enumerate(var_sccs), var in vars
        r = root(i)
        eq = var_eq_matching[var]
        if var in known_derivatives ||
           (eq isa Int && any(in(known_derivatives), 𝑠neighbors(graph, eq)))
            pmin[r] = -Inf
            pmax[r] = Inf
        end
    end
    nsccs = zeros(Int, length(var_sccs))
    for i in eachindex(var_sccs)
        nsccs[root(i)] += 1
    end
    nsccs = zeros(Int, length(var_sccs))
    for i in eachindex(var_sccs)
        nsccs[root(i)] += 1
    end
    merged_any = false
    blocks = Vector{Int}[]
    block_of_root = Dict{Int, Int}()
    for (i, vars) in enumerate(var_sccs)
        r = root(i)
        if pmin[r] < pmax[r] && nsccs[r] > 1
            merged_any = true
            k = get!(block_of_root, r) do
                push!(blocks, Int[])
                length(blocks)
            end
            append!(blocks[k], vars)
        else
            push!(blocks, vars)
        end
    end
    merged_any || return var_sccs
    return blocks
end

# `J` if all its entries are integers representable as `Int8`, converted to `Int`, else
# `nothing`.
function _small_int_jacobian(J)
    J === nothing && return nothing
    for x in J
        isinteger(x) && typemin(Int8) <= Int(x) <= typemax(Int8) || return nothing
    end
    return Int.(J)
end

"""
    $TYPEDSIGNATURES

Perform the dummy derivatives algorithm.

# Arguments

- `jac` is a function taking a list of equation and variable indices, and returning the
  jacobian for the same if it has all integer entries. Otherwise, the function should
  return `nothing`.
- `state_priority` is a function taking the index of a variable and returning its
  priority. Higher priority variables are more likely to be chosen as states.
"""
function dummy_derivative_graph!(
        structure::SystemStructure, var_eq_matching, jac = nothing,
        state_priority = nothing, ::Val{log} = Val(false);
        tearing_alg::TearingAlgorithm = DummyDerivativeTearing(),
        mm = nothing, has_known_variables::Bool = false,
        known_derivatives::BitSet = BitSet(), kwargs...) where {log}
    (; eq_to_diff, var_to_diff, graph) = structure
    diff_to_eq = invview(eq_to_diff)
    diff_to_var = invview(var_to_diff)
    invgraph = invview(graph)
    cranks = has_canonical_ranks(structure) ? get_canonical_ranks(structure) : nothing
    extended_sp = let state_priority = state_priority, var_to_diff = var_to_diff,
        diff_to_var = diff_to_var

        var -> begin
            min_p = max_p = 0
            while var_to_diff[var] !== nothing
                var = var_to_diff[var]
            end
            while true
                p = state_priority(var)
                max_p = max(max_p, p)
                min_p = min(min_p, p)
                (var = diff_to_var[var]) === nothing && break
            end
            min_p < 0 ? min_p : max_p
        end
    end

    var_sccs = find_var_sccs(graph, var_eq_matching)
    var_sccs = merge_dummy_derivative_blocks(
        structure, var_eq_matching, var_sccs, known_derivatives;
        state_priority = state_priority === nothing ? nothing : extended_sp)
    var_perm = Int[]
    var_dummy_scc = Vector{Int}[]
    var_state_priority = Vector{Float64}[]
    eqcolor = falses(nsrcs(graph))
    dummy_derivatives = Int[]
    col_order = Int[]
    neqs = nsrcs(graph)
    nvars = ndsts(graph)
    eqs = Int[]
    vars = Int[]
    next_eq_idxs = Int[]
    next_var_idxs = Int[]
    new_eqs = Int[]
    new_vars = Int[]
    eqs_set = BitSet()
    deferred = Int[]
    for vars′ in var_sccs
        empty!(eqs)
        empty!(vars)
        for var in vars′
            eq = var_eq_matching[var]
            eq isa Int || continue
            diff_to_eq[eq] === nothing || push!(eqs, eq)
            if var_to_diff[var] !== nothing
                error("Invalid SCC")
            end
            is_dummy_candidate(structure, diff_to_var, var) &&
                push!(vars, var)
        end
        isempty(eqs) && continue
        # An equation that is incident to no candidate of the highest level is incident
        # only to lower-order candidates (see `merge_dummy_derivative_blocks`); it is
        # deferred to the level of those candidates.
        empty!(deferred)
        if !isempty(known_derivatives)
            filter!(eqs) do eq
                any(in(vars), 𝑠neighbors(graph, eq)) && return true
                push!(deferred, eq)
                return false
            end
        end

        rank_matching = Matching(max(nvars, neqs))
        isfirst = true
        # The Jacobian is computed anew at a level that receives deferred equations, since
        # it cannot be obtained from the rows of the level above.
        recompute = false
        J = jac === nothing || isempty(eqs) ? nothing : _small_int_jacobian(jac(eqs, vars))
        while true
            nrows = length(eqs)
            if iszero(nrows)
                # All equations of this level are deferred to a lower level
                (isempty(deferred) || isempty(vars)) && break
            end

            if state_priority !== nothing && isfirst
                sp = extended_sp.(vars)
                resize!(var_perm, length(sp))
                if cranks === nothing
                    sortperm!(var_perm, sp)
                else
                    sortperm!(var_perm, collect(zip(sp, @view cranks[vars])))
                end
                permute!(vars, var_perm)
                permute!(sp, var_perm)
                # keep the Jacobian columns aligned with the permuted variable
                # order; `col_order` below indexes into `vars` (#102)
                J === nothing || (J = J[:, var_perm])
                push!(var_dummy_scc, copy(vars))
                push!(var_state_priority, sp)
            end
            # TODO: making the algorithm more robust
            # 1. If the Jacobian is a integer matrix, use Bareiss to check
            # linear independence. (done)
            #
            # 2. If the Jacobian is a single row, generate pivots. (Dynamic
            # state selection.)
            #
            # 3. If the Jacobian is a polynomial matrix, use Gröbner basis (?)
            if recompute
                J = jac === nothing || isempty(eqs) ? nothing : _small_int_jacobian(jac(eqs, vars))
                recompute = false
            elseif J !== nothing && !isfirst
                J = J[next_eq_idxs, next_var_idxs]
            end
            # The Jacobian of a level that receives deferred equations is computed anew, and
            # its elimination can overflow; the structural selection is used instead.
            N = nothing
            if !iszero(nrows) && J !== nothing
                N = try
                    bareiss.nullspace(J; col_order) # modifies col_order
                catch err
                    err isa OverflowError && !isempty(known_derivatives) || rethrow()
                    nothing
                end
                N === nothing && (J = nothing)
            end
            if iszero(nrows)
                rank = 0
            elseif N !== nothing
                rank = length(col_order) - size(N, 2)
                for i in 1:rank
                    push!(dummy_derivatives, vars[col_order[i]])
                end
            else
                empty!(eqs_set)
                union!(eqs_set, eqs)
                rank = 0
                for var in vars
                    eqcolor .= false
                    # We need `invgraph` here because we are matching from
                    # variables to equations.
                    pathfound = construct_augmenting_path!(rank_matching, invgraph, var,
                        Base.Fix2(in, eqs_set), eqcolor)
                    pathfound || continue
                    push!(dummy_derivatives, var)
                    rank += 1
                    rank == nrows && break
                end
                fill!(rank_matching, unassigned)
            end
            if rank != nrows
                @warn "The DAE system is singular!"
            end

            # prepare the next iteration
            if J !== nothing
                empty!(next_eq_idxs)
                empty!(next_var_idxs)
            end
            empty!(new_eqs)
            empty!(new_vars)
            for (i, eq) in enumerate(eqs)
                ∫eq = diff_to_eq[eq]
                # descend by one diff level, but the next iteration of equations
                # must still be differentiated
                ∫eq === nothing && continue
                ∫∫eq = diff_to_eq[∫eq]
                ∫∫eq === nothing && continue
                if J !== nothing
                    push!(next_eq_idxs, i)
                end
                push!(new_eqs, ∫eq)
            end
            for (i, var) in enumerate(vars)
                ∫var = diff_to_var[var]
                ∫var === nothing && continue
                ∫∫var = diff_to_var[∫var]
                ∫∫var === nothing && continue
                if J !== nothing
                    push!(next_var_idxs, i)
                end
                push!(new_vars, ∫var)
            end
            if !isempty(deferred)
                filter!(deferred) do eq
                    any(in(new_vars), 𝑠neighbors(graph, eq)) || return true
                    push!(new_eqs, eq)
                    recompute = true
                    return false
                end
            end
            eqs, new_eqs = new_eqs, eqs
            vars, new_vars = new_vars, vars
            isfirst = false
        end
    end

    if (n_diff_eqs = count(!isnothing, diff_to_eq)) !=
       (n_dummys = length(dummy_derivatives))
        msg = "The number of dummy derivatives ($n_dummys) does not match the number of differentiated equations ($n_diff_eqs)."
        # With known quantities that are not variables (e.g. inputs whose derivatives are
        # variables), a mismatch indicates equations that constrain the known quantities
        # themselves, e.g. an input, rather than their derivatives.
        has_known_variables && throw(InvalidSystemException(msg * " The equations \
            constrain the values of inputs, which are known, not only their derivatives."))
        @warn msg
    end

    tearing_result, extra = if tearing_alg isa DummyDerivativeTearing
        tearing_alg(structure, BitSet(dummy_derivatives); mm)
    else
        tearing_alg(structure, BitSet(dummy_derivatives))
    end
    extra = (; extra..., ddsummary = DummyDerivativeSummary(var_dummy_scc, var_state_priority))
    return tearing_result, extra
end

function is_present(structure, v)::Bool
    (; var_to_diff, graph) = structure
    while true
        # if a higher derivative is present, then it's present
        isempty(𝑑neighbors(graph, v)) || return true
        v = var_to_diff[v]
        v === nothing && return false
    end
end

# Derivatives that are either in the dummy derivatives set or ended up not
# participating in the system at all are not considered differential
function is_some_diff(structure, dummy_derivatives, v)::Bool
    !(v in dummy_derivatives) && is_present(structure, v)
end

# We don't want tearing to give us `y_t ~ D(y)`, so we skip equations with
# actually differentiated variables.
function isdiffed((structure, dummy_derivatives), v)::Bool
    (; var_to_diff, graph) = structure
    diff_to_var = invview(var_to_diff)
    diff_to_var[v] !== nothing && is_some_diff(structure, dummy_derivatives, v)
end

function tearing_with_dummy_derivatives(structure, dummy_derivatives)
    (; var_to_diff) = structure
    # We can eliminate variables that are not selected (differential
    # variables). Selected unknowns are differentiated variables that are not
    # dummy derivatives.
    can_eliminate = falses(length(var_to_diff))
    for (v, dv) in enumerate(var_to_diff)
        dv = var_to_diff[v]
        if dv === nothing || !is_some_diff(structure, dummy_derivatives, dv)
            can_eliminate[v] = true
        end
    end
    var_eq_matching, full_var_eq_matching, var_sccs = tear_graph_modia(structure,
        Base.Fix1(isdiffed, (structure, dummy_derivatives)),
        Union{Unassigned, SelectedState};
        varfilter = Base.Fix1(getindex, can_eliminate))
    for v in 𝑑vertices(structure.graph)
        is_present(structure, v) || continue
        dv = var_to_diff[v]
        (dv === nothing || !is_some_diff(structure, dummy_derivatives, dv)) && continue
        var_eq_matching[v] = SelectedState()
    end
    return var_eq_matching, full_var_eq_matching, var_sccs, can_eliminate
end

struct DummyDerivativeTearing{T <: TearingAlgorithm} <: TearingAlgorithm end
DummyDerivativeTearing() = DummyDerivativeTearing{CarpanzanoTearing}()

function (::DummyDerivativeTearing{T})(
        structure::SystemStructure, dummy_derivatives::Union{BitSet, Tuple{}} = ();
        mm = nothing
    ) where {T}
    (; var_to_diff) = structure
    # We can eliminate variables that are not selected (differential
    # variables). Selected unknowns are differentiated variables that are not
    # dummy derivatives.
    can_eliminate = falses(length(var_to_diff))
    for (v, dv) in enumerate(var_to_diff)
        dv = var_to_diff[v]
        if dv === nothing || !is_some_diff(structure, dummy_derivatives, dv)
            can_eliminate[v] = true
        end
    end
    inner_tearing_alg = if :mm in fieldnames(T)
        T(;
            isder = Base.Fix1(isdiffed, (structure, dummy_derivatives)),
            varfilter = Base.Fix1(getindex, can_eliminate),
            mm
        )
    else
        T(;
            isder = Base.Fix1(isdiffed, (structure, dummy_derivatives)),
            varfilter = Base.Fix1(getindex, can_eliminate)
        )
    end
    tearing_result, inner_extra = inner_tearing_alg(structure)

    for v in 𝑑vertices(structure.graph)
        is_present(structure, v) || continue
        dv = var_to_diff[v]
        (dv === nothing || !is_some_diff(structure, dummy_derivatives, dv)) && continue
        tearing_result.var_eq_matching[v] = SelectedState()
    end

    return tearing_result, (; can_eliminate, inner_extra...)
end
