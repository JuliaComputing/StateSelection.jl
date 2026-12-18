using Test
using OrdinaryDiffEqRosenbrock
import SciMLBase
using ModelingToolkitTearing
import ModelingToolkitTearing as MTKTearing
using ModelingToolkit
using Symbolics
using BipartiteGraphs
using Graphs
import StateSelection
using ModelingToolkit: t_nounits as t, D_nounits as D
import SymbolicUtils as SU
using SymbolicUtils: unwrap
using Setfield
using ForwardDiff
using LinearAlgebra
import ModelingToolkitBase as MTKBase

@testset "`InferredDiscrete` validation" begin
    k = ShiftIndex()
    @variables x(t) y(t)
    @named sys = System([x(k) ~ x(k-1) + x(k-2), D(y) ~ Hold(x) + t], t)
    @test_throws ModelingToolkitTearing.ExpectedDiscreteClockPartitionError mtkcompile(sys)
    @named sys = System([x(k) ~ x(k-1) + x(k-2), D(y) ~ x + t], t)
    @test_throws ModelingToolkitTearing.ExpectedDiscreteClockPartitionError mtkcompile(sys)
end

@testset "`maybe_zeros` is respected" begin
    @variables x(t) y(t)
    @parameters p
    @mtkcompile sys = System([D(x) ~ y, p * y ~ x], t)
    @test issetequal(unknowns(sys), [x])
    @test issetequal(observables(sys), [y])
    @mtkcompile sys = System([D(x) ~ y, p * y ~ x], t; maybe_zeros = Symbolics.SymbolicT[p])
    @test issetequal(unknowns(sys), [x, y])
    @test isempty(observables(sys))
end

# https://github.com/SciML/ModelingToolkit.jl/issues/4282
@testset "`find_eq_solvables!` symbolically removes singular incidences" begin
    @variables x(t) y(t)
    @named sys = System([D(x) ~ 2x, y + 2(x + t) - t * (2x / t - 1) ~ 0], t)
    ts = TearingState(sys; sort_eqs = false)
    @test SU.query(isequal(x), equations(ts)[2].rhs)
    a, b, islin = Symbolics.linear_expansion(equations(ts)[2], x)
    @test SU._iszero(a) && islin
    x_idx = findfirst(isequal(x), ts.fullvars)::Int
    @test Graphs.has_edge(ts.structure.graph, BipartiteEdge(2, x_idx))
    StateSelection.find_solvables!(ts)
    @test !Graphs.has_edge(ts.structure.graph, BipartiteEdge(2, x_idx))
    @test !SU.query(isequal(x), equations(ts)[2].rhs)
end

@testset "Clock inference doesn't only rely on `fullvars` for metadata clock information" begin
    @variables y(t) l(t)
    k = ShiftIndex(Clock(0.1))
    eqs = [
        y(k) ~ -Sample()(l),
        D(l) ~ 20*(Hold()(y) - l)
    ]

    @named cl = System(eqs, t)
    # It should throw this error, not one saying it can't find a clock for an
    # inferreddiscrete partition
    @test_throws ModelingToolkit.HybridSystemNotSupportedException mtkcompile(cl)
end

@testset "`ShiftIndex()` identity is used to propagate clocks" begin
    function Inner1(; name, k)
        @variables wde(t)
        return System([wde(k) ~ 0], t; name)
    end
    function Outer(; name)
        @variables x(t) y(t) z(t)
        k1 = ShiftIndex() # intentionally has no clock
        k2 = ShiftIndex() # different UUID to make sure it is not a hard constraint
        k3 = ShiftIndex(Clock(1 // 10))
        @named inner = Inner1(; k = k1)
        eqs = [
            x(k1) ~ x(k1 - 1) + 1,
            y(k2) ~ y(k2 - 1) + 2,
            # Not `x(k3) + y(k3)` to ensure that `x` and `y` in `TearingState` never have
            # concrete clock metadata.
            z(k3) ~ x + y,
        ]
        return System(eqs, t; systems = [inner], name)
    end
    @named sys = Outer()
    ts = TearingState(sys)
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    @test all(isequal(Clock(1 // 10)), ci.var_domain)
end

@testset "Clock inference handles unscalarized variables" begin
    @variables x(t)[1:3] y(t)
    k = ShiftIndex(Clock(1 // 10))
    # Intentionally avoid `k` in second equation
    eqs = [x(k) ~ x(k - 1) + x(k - 2), y ~ sum(x)]
    @named sys = System(eqs, t)
    ts = TearingState(sys)
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    @test all(isequal(Clock(1 // 10)), ci.var_domain)
end

@testset "non-unit integer coefficients are considered solvable" begin
    # https://github.com/SciML/ModelingToolkit.jl/issues/4322
    @variables x(t) y(t)
    eqs = [
        0 ~ x - y
        0 ~ 2y - x
    ]

    @named sys = System(eqs, t)
    sys = mtkcompile(sys)
    @test isempty(unknowns(sys))
    @test length(observed(sys)) == 2
end

@testset "Duals through inline linear SCC DiffCaches" begin
    @variables x(t) y(t) z(t) w(t) q(t)
    reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
    @mtkcompile sys = System(
        [
            D(x) ~ 2t + 1,
            t * y + x * z + w ~ 4,
            4y + 3z + 2w ~ 7,
            2x * y + 3t * z + w ~ 10,
            D(q) ~ 2w,
        ],
        t
    ) reassemble_alg = reassemble_alg

    prob = ODEProblem(sys, [x => 1, q => 1], (0.0, 1.0); guesses = [x => 1, y => 1, z => 1, w => 1, q => 1])

    buffer = similar(prob.u0)
    @test_nowarn ForwardDiff.jacobian(buffer, prob.u0) do du, u
        @test eltype(u) <: ForwardDiff.Dual
        prob.f.f.f_iip(du, u, prob.p, 1.0)
    end
    @test_nowarn ForwardDiff.derivative(buffer, 1.2) do du, t
        @test t isa ForwardDiff.Dual
        prob.f.f.f_iip(du, prob.u0, prob.p, t)
    end
end

@testset "Inline linear SCC solve does not allocate per call" begin
    @variables x(t) = 1.0 y(t) = 1.0 z(t) = 1.0 w(t) = 1.0 q(t) = 1.0
    reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
    # `A` depends on `x`, so the SCC cannot be solved symbolically and is emitted as a
    # runtime solve. `D(q)` reads the SCC, so the solve is live in the RHS.
    eqs = [
        D(x) ~ 2t + 1,
        (2 + x) * y + x * z + w ~ 4,
        (4 + x) * y + 3z + 2w ~ 7,
        2x * y + (3 + x) * z + w ~ 10,
        D(q) ~ 2w + 3z + y,
    ]
    @mtkcompile sys = System(eqs, t) reassemble_alg = reassemble_alg

    blk = only(MTKTearing.inline_linear_systems(sys))
    @test SU.operation(unwrap(blk.expression)) === MTKTearing.INLINE_LINEAR_SCC_OP

    prob = ODEProblem(sys, [], (0.0, 1.0))
    du = similar(prob.u0)
    f! = prob.f.f
    f!(du, prob.u0, prob.p, 0.0)
    # the solve used to build a fresh `LinearProblem` and `LinearCache` per call, which
    # cost ~1.4 kB and 23 allocations regardless of the size of the system
    @test @allocated(f!(du, prob.u0, prob.p, 0.0)) < 256
    # and the cache lookup used to box its key on every call
    A, b = rand(2, 2), rand(2)
    MTKTearing.get_inline_linsolve_cache(A, b)
    @test @allocated(MTKTearing.get_inline_linsolve_cache(A, b)) == 0

    # the same system without inlining is the reference for the values
    @mtkcompile refsys = System(eqs, t)
    refprob = ODEProblem(refsys, [], (0.0, 1.0))
    refdu = similar(refprob.u0)
    refprob.f.f(refdu, refprob.u0, refprob.p, 0.0)
    @test du[1] ≈ refdu[1]
end

@testset "`numeric_ldiv!` solves in place and stays rank tolerant" begin
    A = [2.0 1.0; 1.0 3.0]
    b = [1.0, 2.0]
    expected = A \ b
    u = MTKTearing.numeric_ldiv!(copy(A), b)
    @test u ≈ expected
    # the solution is written into `b`, which is scratch in the emitted code
    @test b ≈ expected
    @test u === b

    # reusing the cache must not carry anything over between solves
    A2 = [4.0 1.0; 2.0 5.0]
    b2 = [3.0, 1.0]
    @test MTKTearing.numeric_ldiv!(copy(A2), b2) ≈ A2 \ [3.0, 1.0]

    # a singular system still goes through LinearSolve's default algorithm, which returns
    # the minimum-norm least squares solution
    S = [1.0 2.0; 2.0 4.0]
    @test MTKTearing.numeric_ldiv!(copy(S), [1.0, 2.0]) ≈ pinv(S) * [1.0, 2.0]

    # and the cache recovers for the next well conditioned solve of the same shape
    @test MTKTearing.numeric_ldiv!(copy(A), [1.0, 2.0]) ≈ expected

    # another right-hand side for the same matrix reuses the factorization, in place
    c = [3.0, -1.0]
    @test MTKTearing.numeric_ldiv_again!(A, c) ≈ A \ [3.0, -1.0]
    @test c ≈ A \ [3.0, -1.0]
    @test @allocated(MTKTearing.numeric_ldiv_again!(A, c)) == 0
    # also after the fallback for a singular matrix
    MTKTearing.numeric_ldiv!(copy(S), [1.0, 2.0])
    @test MTKTearing.numeric_ldiv_again!(S, [3.0, 1.0]) ≈ pinv(S) * [3.0, 1.0]
end

@testset "Inline linear SCC derivatives stay correct across repeated solves" begin
    @variables x(t) = 1.0 y(t) = 1.0 z(t) = 1.0 w(t) = 1.0 q(t) = 1.0
    reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
    @mtkcompile sys = System(
        [
            D(x) ~ 2t + 1,
            (2 + x) * y + x * z + w ~ 4,
            (4 + x) * y + 3z + 2w ~ 7,
            2x * y + (3 + x) * z + w ~ 10,
            D(q) ~ 2w + 3z + y,
        ],
        t
    ) reassemble_alg = reassemble_alg

    jac(prob, tv) = ForwardDiff.jacobian(
        (du, u) -> (prob.f.f(du, u, prob.p, tv); nothing),
        similar(prob.u0), copy(prob.u0)
    )

    prob1 = ODEProblem(sys, [x => 1.0, q => 1.0], (0.0, 1.0))
    prob2 = ODEProblem(sys, [x => 2.5, q => 3.0], (0.0, 1.0))

    # the solve cache is task local, so a fresh task builds it from scratch and its first
    # solve is the reference value
    J1 = fetch(Threads.@spawn jac(prob1, 0.3))
    J2 = fetch(Threads.@spawn jac(prob2, 0.3))
    # the two problems must actually differ or this cannot detect a stale cache
    @test !isapprox(J1, J2)

    # evaluating `prob1` on a cache already primed by `prob2` must still give `prob1`'s
    # jacobian. Writing `A` into the cache without letting LinearSolve invalidate it leaves
    # both the primal matrix and the partials of the previous solve in place, so the answer
    # is the previous system's, and nothing warns.
    @test fetch(Threads.@spawn (jac(prob2, 0.3); jac(prob1, 0.3))) ≈ J1
    @test fetch(Threads.@spawn all(i -> jac(prob1, 0.3) ≈ J1, 1:5))
    @test fetch(Threads.@spawn all(i -> jac(prob1, 0.3) ≈ J1 && jac(prob2, 0.3) ≈ J2, 1:5))
end

@testset "Two inline linear SCCs of the same shape don't share a result buffer" begin
    @variables x(t) = 1.0 q(t) = 1.0
    @variables y(t) = 1.0 z(t) = 1.0 w(t) = 1.0
    @variables a(t) = 1.0 c(t) = 1.0 d(t) = 1.0
    reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
    # two independent SCCs that both reduce to 2x2, so they share a cache
    eqs = [
        D(x) ~ 2t + 1,
        (2 + x) * y + x * z + w ~ 4,
        (4 + x) * y + 3z + 2w ~ 7,
        2x * y + (3 + x) * z + w ~ 10,
        (2 + x) * a + x * c + d ~ 5,
        (4 + x) * a + 3c + 2d ~ 8,
        2x * a + (3 + x) * c + d ~ 11,
        D(q) ~ 2w + 3z + y + 2d + 3c + a,
    ]
    @mtkcompile sys = System(eqs, t) reassemble_alg = reassemble_alg
    @test length(MTKTearing.inline_linear_systems(sys)) == 2

    prob = ODEProblem(sys, [], (0.0, 1.0))
    du = similar(prob.u0)
    prob.f.f(du, prob.u0, prob.p, 0.0)

    @mtkcompile refsys = System(eqs, t)
    refprob = ODEProblem(refsys, [], (0.0, 1.0))
    refdu = similar(refprob.u0)
    refprob.f.f(refdu, refprob.u0, refprob.p, 0.0)
    @test du[1] ≈ refdu[1]
end

include("enzyme.jl")

@testset "`inline_linear_systems` diagnostic" begin
    @variables x(t) y(t) z(t) w(t) q(t)
    ralg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
    # The algebraic SCC (y, z, w) is solved as one inline linear system.
    @mtkcompile sys = System(
        [
            D(x) ~ 2t + 1,
            t * y + x * z + w ~ 4,
            4y + 3z + 2w ~ 7,
            2x * y + 3t * z + w ~ 10,
            D(q) ~ 2w,
        ],
        t
    ) reassemble_alg = ralg

    blocks = inline_linear_systems(sys)
    @test length(blocks) == 1
    blk = only(blocks)
    @test blk isa InlineLinearSystem
    @test blk.size == 2
    @test length(blk.variables) == blk.size
    @test issubset(blk.variables, Set([y, z, w]))
    # the retained expression is the solve term `A \ b`
    @test SU.operation(unwrap(blk.expression)) === MTKTearing.INLINE_LINEAR_SCC_OP
    @test length(SU.arguments(unwrap(blk.expression))) == 2

    # a system with no inline linear solve yields no blocks
    @mtkcompile sys2 = System([D(x) ~ x], t)
    @test isempty(inline_linear_systems(sys2))
end

@testset "`find_eq_solvables!` with `may_be_zero = true` doesn't push 0 elements to `coeffs`" begin
    @variables x y z
    @named sys = System([x + y + z ~ 0])
    ts = TearingState(sys)
    # Artificially remove symbolic incidence
    @set! ts.sys.eqs = [0 ~ -x]
    ts.structure.solvable_graph = BipartiteGraph(1, 3)
    to_rm = Int[]
    coeffs = Int[]
    StateSelection.find_eq_solvables!(ts, 1, to_rm, coeffs)
    @test issetequal(ts.fullvars[to_rm], [y, z])
    # Previously, this would have zeros corresponding to `y` and `z`, and yet the incidence for those
    # variables is removed from `ts.structure.graph`. This would cause incorrect values in `linear_subsys_adjmat!`
    @test coeffs == [-1]
end

@testset "Inline linear SCC uses strict form of `linear_expansion`" begin
    @variables x(t) y(t) z(t) w(t) p(t)
    # Without strict form, the `ifelse` is considered linear in `z`
    @test_nowarn @mtkcompile sys = System(
        [
            D(x) ~ 2x + t
            y + 2z + 3w ~ 4
            2y + 4ifelse(z < 0, 2z, 3z) + 7w ~ 12
            3y - 2z + 5w ~ 13
            D(p) ~ 2y + 3w + z
        ], t
    ) reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)
end

@testset "`system_subset(::SystemStructure)` subsets `.state_priorities`" begin
    @variables x(t) y(t) [state_priority = 2] z(t) [state_priority = 5]
    @named sys = System([D(x) ~ x, D(y) ~ y, D(z) ~ z], t)
    ts = TearingState(sys)

    # Confirm priorities are set as expected in the full structure
    x_idx = findfirst(isequal(x), ts.fullvars)::Int
    y_idx = findfirst(isequal(y), ts.fullvars)::Int
    z_idx = findfirst(isequal(z), ts.fullvars)::Int
    @test ts.structure.state_priorities[x_idx] == 0
    @test ts.structure.state_priorities[y_idx] == 2
    @test ts.structure.state_priorities[z_idx] == 5

    # Subset to only y and z
    ieqs = [𝑑neighbors(ts.structure.graph, y_idx); 𝑑neighbors(ts.structure.graph, z_idx)]
    ivars = [y_idx, z_idx, ts.structure.var_to_diff[y_idx], ts.structure.var_to_diff[z_idx]]
    sub = MTKTearing.system_subset(ts.structure, ieqs, ivars)
    @test sub.state_priorities == [2, 5, 2, 5]
end

@testset "`trivial_tearing!` does not eliminate variables with positive state priority" begin
    # y only appears in `y ~ 2x`, making it a candidate for trivial tearing
    @variables x(t) y(t)
    @named sys = System([D(x) ~ x, y ~ 2x], t)
    ts = TearingState(sys)
    StateSelection.trivial_tearing!(ts)
    # Without state_priority, y is trivially torn into additional_observed
    @test findfirst(isequal(y), ts.fullvars) === nothing
    @test any(eq -> isequal(eq.lhs, y), ts.additional_observed)

    # With positive state_priority, y should not be trivially torn
    @variables x(t) y(t) [state_priority = 1]
    @named sys = System([D(x) ~ x, y ~ 2x], t)
    ts = TearingState(sys)
    StateSelection.trivial_tearing!(ts)
    @test findfirst(isequal(y), ts.fullvars) !== nothing
    @test !any(eq -> isequal(eq.lhs, y), ts.additional_observed)
end

@testset "dummy derivative SCC removals are sorted" begin
    @variables q1(t) q2(t) q3(t) w1(t) w2(t) w3(t)
    @variables r1(t) r2(t) r3(t) s1(t) s2(t) s3(t)
    @variables a1(t) a2(t) a3(t) tau1(t) tau2(t) tau3(t)
    q = [q1, q2, q3]
    w = [w1, w2, w3]
    r = [r1, r2, r3]
    s = [s1, s2, s3]
    a = [a1, a2, a3]
    tau = [tau1, tau2, tau3]
    M = [2.0 0.2 0.1; 0.2 1.5 0.3; 0.1 0.3 1.0]
    N = 100.0
    J = 0.01

    eqs = Equation[]
    append!(eqs, [D(q[i]) ~ w[i] for i in 1:3])
    append!(eqs, [r[i] ~ N * q[i] for i in 1:3])
    append!(eqs, [D(r[i]) ~ s[i] for i in 1:3])
    append!(eqs, [D(s[i]) ~ a[i] for i in 1:3])
    append!(eqs, [J * a[i] ~ tau[i] for i in 1:3])
    append!(eqs, [sum(M[i, j] * D(w[j]) for j in 1:3) ~ -(q[i] + N * tau[i]) for i in 1:3])

    perm = [10, 5, 13, 8, 1, 6, 15, 11, 12, 18, 14, 7, 9, 3, 17, 2, 4, 16]
    @named sys = System(eqs[perm], t)
    compiled = mtkcompile(sys; sort_eqs = false)
    @test length(unknowns(compiled)) == length(equations(compiled))
end

@testset "`rm_eqs_vars!` does not require calling `complete`" begin
    @variables x(t) y(t)
    @named sys = System([D(x) ~ 2x + 1, D(y) ~ 2y + 1], t)
    ts = TearingState(sys)
    xidx = findfirst(isequal(x), ts.fullvars)::Int
    dxidx = ts.structure.var_to_diff[xidx]::Int
    eqidx = only(𝑑neighbors(ts.structure.graph, dxidx))::Int
    StateSelection.rm_eqs_vars!(ts, [eqidx], [xidx, dxidx])
    @test length(equations(ts)) == 1
    @test length(ts.fullvars) == 2
end

@testset "`rm_eqs_vars!` allows removing variables with an anti-derivative" begin
    @variables x(t)
    @named sys = System([D(x) ~ 2x], t)
    ts = TearingState(sys)
    xidx = findfirst(isequal(x), ts.fullvars)::Int
    dxidx = ts.structure.var_to_diff[xidx]::Int
    eqidx = only(𝑑neighbors(ts.structure.graph, dxidx))::Int
    StateSelection.rm_eqs_vars!(ts, [eqidx], [dxidx])
    @test length(equations(ts)) == 0
    @test length(ts.fullvars) == 1
    @test ts.structure.var_to_diff[1] === nothing
end

@testset "Unknowns in underdetermined systems aren't counted twice" begin
    @variables x[1:3]
    @mtkcompile sys = System([x[1] ~ 2x[2]+3x[3], x[2]^3 + x[3]^3 - 9 ~ 0], [x[1], x[2], x[3]], []) fully_determined=false
    # Without the fix in https://github.com/JuliaComputing/StateSelection.jl/pull/80
    # `unknowns` prior to running `tearing_hacks` will contain `x[3]` twice, so
    # the observed equation `x ~ [x[1], x[2], x[3]]` won't be added.
    @test isequal(observables(sys)[2], x)
end

const InferredDiscrete = MTKTearing.InferredClock.InferredDiscrete

struct Op1 <: Symbolics.Operator end
Op1(x, y) = Op1()(unwrap(x), unwrap(y))
(o::Op1)(x, y) = Symbolics.STerm(o, [x, y]; type = SU.symtype(x), shape = SU.shape(x))
SU.promote_symtype(::Op1, T::SU.TypeT, T2::SU.TypeT) = T
SU.promote_shape(::Op1, @nospecialize(sh::SU.ShapeT), @nospecialize(sh2::SU.ShapeT)) = sh
MTKTearing.input_timedomain(::Op1, _) = MTKTearing.InputTimeDomainElT[InferredDiscrete(1), InferredDiscrete(2)]
MTKTearing.output_timedomain(::Op1, _) = InferredDiscrete(2)
MTKTearing.is_transparent_operator(::Op1) = true
MTKTearing.is_timevarying_operator(::Op1) = true

struct Op2 <: Symbolics.Operator end
Op2(x, y) = Op2()(unwrap(x), unwrap(y))
(o::Op2)(x, y) = Symbolics.STerm(o, [x, y]; type = SU.symtype(x), shape = SU.shape(x))
SU.promote_symtype(::Op2, T::SU.TypeT, T2::SU.TypeT) = T
SU.promote_shape(::Op2, @nospecialize(sh::SU.ShapeT), @nospecialize(sh2::SU.ShapeT)) = sh
MTKTearing.input_timedomain(::Op2, _) = MTKTearing.InputTimeDomainElT[InferredDiscrete(1), InferredDiscrete(1)]
MTKTearing.output_timedomain(::Op2, _) = InferredDiscrete(2)
MTKTearing.is_transparent_operator(::Op2) = true
MTKTearing.is_timevarying_operator(::Op2) = true

struct Op3 <: Symbolics.Operator end
Op3(x) = Op3()(unwrap(x))
(o::Op3)(x::Symbolics.SymbolicT) = Symbolics.STerm(o, [x]; type = SU.symtype(x), shape = SU.shape(x))
SU.promote_symtype(::Op3, T::SU.TypeT) = T
SU.promote_shape(::Op3, @nospecialize(sh::SU.ShapeT)) = sh
MTKTearing.input_timedomain(::Op3, _) = MTKTearing.InputTimeDomainElT[InferredDiscrete(1)]
MTKTearing.output_timedomain(::Op3, _) = InferredDiscrete(1)
MTKTearing.is_transparent_operator(::Op3) = true
MTKTearing.is_timevarying_operator(::Op3) = true

@testset "Clock inference handles nested clock operators correctly" begin
    @variables x(t) y(t) z(t) w(t)
    clk1 = Clock(0.1)
    clk2 = Clock(0.2)
    k1 = ShiftIndex(clk1)
    k2 = ShiftIndex(clk2)

    # From `Op1`, we should infer that `clock_of(z) == clock_of(y)`
    # From `Op2`, we should infer that `clock_of(w) == clock_of(Op3(x))`
    # from `Op3`, we should infer that `clock_of(x) == clock_of(Op3(x))`
    # The `+ x` in `Op1` is just so that `Op2(..)` has a defined clock
    eqs = [
        z(k1) ~ Op1(Op2(Op3(x), w) + x, 3sin(y))
        x ~ x(k2-1) + 1
    ]
    @named sys = System(eqs, t, [x, y, z, w], [])
    ts = TearingState(sys)
    @test issetequal(ts.fullvars, [x, x(k2-1), y, z, w, Op3(x), Op2(Op3(x), w), Op1(Op2(Op3(x), w) + x, 3sin(y))])
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    idx = findfirst(isequal(w), ts.fullvars)
    @test ci.var_domain[idx] == clk2
    idx = findfirst(isequal(Op3(x)), ts.fullvars)
    @test ci.var_domain[idx] == clk2
    idx = findfirst(isequal(Op2(Op3(x), w)), ts.fullvars)
    @test ci.var_domain[idx] == clk2
    idx = findfirst(isequal(Op1(Op2(Op3(x), w) + x, 3sin(y))), ts.fullvars)
    @test ci.var_domain[idx] == clk1

    @test ci.expression_clocks[x] == clk2
    @test ci.expression_clocks[Op3(x)] == clk2
    @test ci.expression_clocks[w] == clk2
    @test ci.expression_clocks[Op2(Op3(x), w) + x] == clk2
    @test ci.expression_clocks[3sin(y)] == clk1

    # Check that this errors if `+ x` is not present.
    eqs = [
        z(k1) ~ Op1(Op2(Op3(x), w), 3sin(y))
        x ~ x(k2-1) + 1
    ]
    @named sys = System(eqs, t, [x, y, z, w], [])
    ts = TearingState(sys)
    @test issetequal(ts.fullvars, [x, x(k2-1), y, z, w, Op3(x), Op2(Op3(x), w), Op1(Op2(Op3(x), w), 3sin(y))])
    ci = MTKTearing.ClockInference(ts)
    @test_throws MTKTearing.ExpectedDiscreteClockPartitionError MTKTearing.infer_clocks!(ci)
end

@testset "Time-invariant parameter arguments of clock operators are not given a clock" begin
    @parameters p q[1:2]
    @discretes d(t)
    @variables x(t) h(t) y(t)
    clk1 = Clock(0.1)
    clk2 = Clock(0.2)
    clk3 = Clock(0.3)
    k1 = ShiftIndex(clk1)
    k2 = ShiftIndex(clk2)
    k3 = ShiftIndex(clk3)

    for par in (p, q[1], Initial(x))
        @test MTKTearing.is_time_invariant_parameter(unwrap(par))
    end
    for nonpar in (d, x, 2p)
        @test !MTKTearing.is_time_invariant_parameter(unwrap(nonpar))
    end

    # The parameter is an argument on `Op1`'s output clock `clk1`, and is also
    # read on `clk2`.
    for par in (p, q[1])
        eqs = [
            x(k1) ~ 0.5x(k1 - 1)
            h(k2) ~ 0.5h(k2 - 1) + par
            y(k1) ~ x(k1) + Op1(h, par)
        ]
        @named sys = System(eqs, t, [x, h, y], [p, q])
        ts = TearingState(sys)
        ci = MTKTearing.ClockInference(ts)
        MTKTearing.infer_clocks!(ci)
        @test !haskey(ci.expression_clocks, unwrap(par))
        @test ci.expression_clocks[h] == clk2
        @test ci.var_domain[findfirst(isequal(h), ts.fullvars)] == clk2
        @test ci.var_domain[findfirst(isequal(Op1(h, par)), ts.fullvars)] == clk1
    end

    # `p` is an argument of two `Op1`s with outputs on `clk1` and `clk3`.
    @variables x(t) h(t) z(t)
    eqs = [
        x(k1) ~ 0.5x(k1 - 1) + Op1(h, p)
        h(k2) ~ 0.5h(k2 - 1)
        z(k3) ~ 0.5z(k3 - 1) + Op1(x, p)
    ]
    @named sys = System(eqs, t, [x, h, z], [p])
    ts = TearingState(sys)
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    @test !haskey(ci.expression_clocks, p)
    @test ci.var_domain[findfirst(isequal(x), ts.fullvars)] == clk1
    @test ci.var_domain[findfirst(isequal(h), ts.fullvars)] == clk2
    @test ci.var_domain[findfirst(isequal(z), ts.fullvars)] == clk3
    @test ci.var_domain[findfirst(isequal(Op1(h, p)), ts.fullvars)] == clk1
    @test ci.var_domain[findfirst(isequal(Op1(x, p)), ts.fullvars)] == clk3
    @test issetequal(ci.all_clocks, [clk1, clk2, clk3])
end

@testset "Equation sorting does safe exponentiation" begin
    # https://github.com/SciML/ModelingToolkit.jl/issues/4708
    @variables x(t) y(t)
    @named sys = System([D(x) ~ -x, y ~ (1 - 2x)^0.5], t)
    # This used to run `(-2) ^ 0.5` which hit a `DomainError`
    @test_nowarn mtkcompile(sys)
end

@testset "Initialization equations are scalarized in `mtkcompile`" begin
    @variables x(t)[1:2]
    @mtkcompile sys = System([D(x) ~ x], t; initialization_eqs = [x.^2 ~ 2ones(2)])
    @test issetequal(initialization_equations(sys), [x[1]^2 ~ 2, x[2]^2 ~ 2])
end

@testset "`init_eqs_source` is tracked consistently with initialization equations" begin
    function Inner(; name)
        @variables x(t)[1:2] y(t)
        return System(
            [D(x) ~ -x, D(y) ~ -y], t, [x, y], []; name,
            initialization_eqs = [x .^ 2 ~ 2ones(2), y ~ 1.0]
        )
    end
    @named inner = Inner()
    @variables z(t)
    @named outer = System(
        [D(z) ~ -z], t, [z], []; systems = [inner], initialization_eqs = [z ~ inner.y]
    )
    flat, src_info = MTKBase.expand_connections(outer, Val(true))
    @test src_info.init_eqs_source == [[:outer], [:outer, :inner], [:outer, :inner]]

    ts_eager = TearingState(flat, src_info)
    @test length(ts_eager.init_eqs_source) == length(initialization_equations(ts_eager.sys))
    @test ts_eager.init_eqs_source == [[:outer], [:outer, :inner], [:outer, :inner], [:outer, :inner]]

    ts_deferred = TearingState(flat, src_info; defer_scalarization = true)
    # not yet expanded per scalar equation
    @test ts_deferred.init_eqs_source == src_info.init_eqs_source
    MTKTearing.scalarize_tearing_state_eqs!(ts_deferred)
    @test ts_deferred.init_eqs_source == ts_eager.init_eqs_source
    @test isequal(
        initialization_equations(ts_deferred.sys), initialization_equations(ts_eager.sys)
    )

    # Subsetting (as done for clock partitions) keeps sources aligned with init equations
    ts = TearingState(flat, src_info; defer_scalarization = true)
    neqs = length(equations(ts))
    nvars = length(ts.fullvars)
    sub = MTKTearing.system_subset(ts, collect(1:neqs), [3, 1], collect(1:nvars))
    @test sub.init_eqs_source == [[:outer, :inner], [:outer]]
    @test isequal(initialization_equations(sub.sys), initialization_equations(ts.sys)[[3, 1]])

    # Without source information nothing is tracked
    @test isempty(TearingState(outer).init_eqs_source)
    # Old-style source information (no init sources) is accepted
    old_info = MTKBase.EquationSourceInformation(src_info.eqs_source, src_info.is_connection_equation)
    @test isempty(TearingState(flat, old_info).init_eqs_source)

    # End to end through `mtkcompile`
    sys = mtkcompile(outer)
    srcs = MTKBase.get_tearing_state(sys).init_eqs_source
    @test length(srcs) == length(initialization_equations(sys)) == 4
    @test sort(srcs) == sort(ts_eager.init_eqs_source)
end

@testset "`TearingState` does not drop initial conditions for partially present array variables" begin
    # This tends to happen in initialization systems, especially after `full_equations` init since
    # only part of the array is in the unknowns of the DAE.
    @variables x(t)[1:5]
    @named sys = System([D(x[1]) ~ x[1]], t, [x], []; initial_conditions = [x => ones(5)])
    ts = TearingState(sys)
    @test haskey(initial_conditions(ts.sys), x)
end

struct EnforcedInputClockOp <: Symbolics.Operator
    clk
end
(o::EnforcedInputClockOp)() = o(0.0)
(o::EnforcedInputClockOp)(x) = Symbolics.STerm(o, [x]; type = SU.symtype(x), shape = SU.shape(x))
SU.promote_symtype(::EnforcedInputClockOp, T::SU.TypeT) = T
SU.promote_shape(::EnforcedInputClockOp, @nospecialize(sh::SU.ShapeT)) = sh
MTKTearing.input_timedomain(op::EnforcedInputClockOp, _) = MTKTearing.InputTimeDomainElT[op.clk]
MTKTearing.output_timedomain(::EnforcedInputClockOp, _) = InferredDiscrete(2)
MTKTearing.is_transparent_operator(::EnforcedInputClockOp) = true
MTKTearing.is_timevarying_operator(::EnforcedInputClockOp) = true
ModelingToolkit.validate_operator(::EnforcedInputClockOp, args...; kws...) = nothing

@testset "Clocks with no equations or variables are retained" begin
    @variables x(t)
    clk1 = Clock(0.1)
    clk2 = Clock(0.2)
    k = ShiftIndex(clk1)
    @named sys = System([x(k) ~ x(k-1) + EnforcedInputClockOp(clk2)()], t)
    ts = TearingState(sys)
    @test any(isequal(EnforcedInputClockOp(clk2)()), ts.fullvars)
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    @test issetequal(ci.all_clocks, [clk1, clk2])
    tss, inputs, cid, id2clock = MTKTearing.split_system(ci)
    @test length(tss) == length(id2clock) == 2
    @test issetequal(id2clock, [clk1, clk2])
    idx = findfirst(isequal(clk2), id2clock)
    @test isempty(tss[idx].fullvars)
end

@testset "`TearingState` `defer_scalarization`" begin
    @testset "deferred construction leaves array equations unscalarized" begin
        @variables x(t)[1:3] y(t)
        @named sys = System([D(x) ~ x, y ~ sum(x)], t)

        ts = TearingState(sys; defer_scalarization = true)
        # The array equation and the equation referencing `x` as a whole are kept as-is,
        # i.e. not flattened into one equation per array element.
        @test length(equations(ts)) == 2
        @test any(eq -> SU.is_array_shape(SU.shape(eq.lhs)), equations(ts))
        # Since there are array-shaped equations, the incidence graph is left empty
        # (to be filled in later by `scalarize_tearing_state_eqs!`).
        @test ts.structure.graph.ne == 0
        # `fullvars` must still be fully scalarized even though equations are not: there
        # should be no leftover "whole array" entry (e.g. `D(x)` itself, as opposed to
        # `D(x[1])`, `D(x[2])`, `D(x[3])`) alongside its scalar components.
        @test all(v -> isempty(SU.shape(v)), ts.fullvars)
        @test length(ts.fullvars) == 7 # D(x[1]), D(x[2]), D(x[3]), x[1], x[2], x[3], y
    end

    @testset "`scalarize_tearing_state_eqs!` matches eager scalarization" begin
        @variables x(t)[1:3] y(t)
        @named sys = System([D(x) ~ x, y ~ sum(x)], t)

        ts_eager = TearingState(sys)
        ts_deferred = TearingState(sys; defer_scalarization = true)
        MTKTearing.scalarize_tearing_state_eqs!(ts_deferred)

        @test isequal(ts_eager.fullvars, ts_deferred.fullvars)
        @test collect(equations(ts_eager)) == collect(equations(ts_deferred))
        @test length(equations(ts_deferred)) == 4
        neqs = length(equations(ts_deferred))
        nvars = length(ts_deferred.fullvars)
        for ieq in 1:neqs, ivar in 1:nvars
            @test Graphs.has_edge(ts_eager.structure.graph, BipartiteEdge(ieq, ivar)) ==
                  Graphs.has_edge(ts_deferred.structure.graph, BipartiteEdge(ieq, ivar))
        end
    end

    @testset "no array equations: deferral is a no-op" begin
        @variables a(t) b(t)
        @named sys = System([D(a) ~ b, b ~ 2a], t)

        ts_eager = TearingState(sys)
        ts_deferred = TearingState(sys; defer_scalarization = true)
        # No array-shaped equations, so the graph is built eagerly regardless of
        # `defer_scalarization`.
        @test ts_deferred.structure.graph.ne == ts_eager.structure.graph.ne > 0

        graph_before = ts_deferred.structure.graph
        MTKTearing.scalarize_tearing_state_eqs!(ts_deferred)
        # A true no-op: the graph is not rebuilt.
        @test ts_deferred.structure.graph === graph_before
        @test isequal(ts_eager.fullvars, ts_deferred.fullvars)
        @test collect(equations(ts_eager)) == collect(equations(ts_deferred))
    end

    @testset "`scalarize_tearing_state_eqs!` is idempotent" begin
        @variables x(t)[1:3] y(t)
        @named sys = System([D(x) ~ x, y ~ sum(x)], t)
        ts = TearingState(sys; defer_scalarization = true)
        MTKTearing.scalarize_tearing_state_eqs!(ts)
        neqs, nvars = length(equations(ts)), length(ts.fullvars)
        eqs_before = collect(equations(ts))
        MTKTearing.scalarize_tearing_state_eqs!(ts)
        @test length(equations(ts)) == neqs
        @test length(ts.fullvars) == nvars
        @test collect(equations(ts)) == eqs_before
    end

    @testset "`eqs_source` is scalarized consistently with equations" begin
        @variables x(t)[1:3] y(t)
        @named sys = System([D(x) ~ x, y ~ sum(x)], t)
        src_info = MTKBase.EquationSourceInformation([[:a], [:b]], falses(2))

        ts_eager = TearingState(sys, src_info)
        ts_deferred = TearingState(sys, src_info; defer_scalarization = true)
        @test ts_deferred.eqs_source == [[:a], [:b]] # not yet expanded per scalar equation
        MTKTearing.scalarize_tearing_state_eqs!(ts_deferred)

        @test ts_eager.eqs_source == ts_deferred.eqs_source
        @test ts_deferred.eqs_source == [[:a], [:a], [:a], [:b]]
    end
end

@testset "`TearingState` ctor for `x[i]` where `i` is a variable" begin
    N = 3
    dt = 0.1
    clock1 = Clock(dt)
    k = ShiftIndex(clock1)

    @variables u(t) y(t) i(t)::Int
    @variables x(t)[1:N] = zeros(N)

    eqs = Equation[
        u ~ sin(t);
        [x[i + 1](k) ~ u(k - i) for i in 0:(N - 1)];
        y(k) ~ x(k)[Symbolics.unwrap(i)];
        i(k) ~ ifelse(i(k - 1) + 1 > N, 1, i(k - 1) + 1)
    ]

    @named cl = System(eqs, t)
    @test_nowarn TearingState(cl)
end

@testset "`inline_linear_sccs` does not eliminate irreducible variables" begin
    @variables x(t) y(t)
    @variables e(t) [irreducible = true]
    @variables c(t) [irreducible = true] d(t) [irreducible = true]
    # `d` is marked as algebraic in a singleton SCC with equation `c ~ d`. Inline linear
    # SCCs would otherwise solve this equation for `d`.
    @mtkcompile sys = System(
        [
            D(x) ~ x,
            D(c) ~ -c,
            e ~ x,
            c ~ d,
            y ~ c,
        ], t
    ) reassemble_alg = MTKTearing.DefaultReassembleAlgorithm(; inline_linear_sccs = true)

    @test Set(unknowns(sys)) == Set([e, c, d])
end

@testset "Inline linear SCCs keep the incidence of variables they make observed" begin
    # The jacobian sparsity of a torn system is read off the tearing graph. A variable
    # solved by an inline linear SCC and made observed must leave behind its dependencies
    # in the equations that use it, e.g. `D(x) ~ xˍt` with `xˍt` a function of `x` and `y`,
    # including the block's own equations, e.g. `b ~ -2a` with `a` torn in case 3.
    @variables x(t) y(t) a(t) b(t)
    @variables z(t)[1:3]
    A = [1 0.3 0.2; 0.1 1 0.4; 0.2 0.1 1]
    cases = [
        [D(x) + 0.5D(y) ~ y - x, D(y) + 0.5D(x) ~ x - y],
        [sum(A[i, j] * D(z[j]) for j in 1:3) ~ -z[i] + z[mod1(i + 1, 3)]^2 for i in 1:3],
        [D(x) ~ b, a + 0.5b ~ 0, 0.3a - b ~ cos(x)],
    ]
    # `analytical_linear_scc_limit = 0` sends blocks larger than 1x1 through `LinearSolve`
    @testset "case $i, analytical_linear_scc_limit = $limit" for (i, eqs) in enumerate(cases), limit in (0, 2)
        ralg = MTKTearing.DefaultReassembleAlgorithm(;
            inline_linear_sccs = true, analytical_linear_scc_limit = limit
        )
        sys = mtkcompile(System(eqs, t; name = :sys); reassemble_alg = ralg)
        @test !isempty(observed(sys))
        if i == 2 && limit == 0
            @test !isempty(inline_linear_systems(sys))
        end
        S = MTKBase.jacobian_sparsity(sys)
        prob = ODEProblem(
            sys, Dict(u => 0.3 for u in unknowns(sys)), (0.0, 1.0); build_initializeprob = false
        )
        u = collect(range(0.5; step = 0.25, length = length(prob.u0)))
        J = ForwardDiff.jacobian(u) do u
            du = similar(u)
            prob.f(du, u, prob.p, 0.1)
            du
        end
        @test all(S .| iszero.(J))
    end
end

@testset "`TearingState` ignores `MTK.HOMOTOPY_LAMBDA`" begin
    @variables x(t)
    @named sys = System([D(x) ~ x * MTKBase.HOMOTOPY_LAMBDA], t, [x], [])
    @test_nowarn TearingState(sys)
end

@testset "Deferred scalarization with discrete array equation rebuilds continuous partition incidence graph" begin
    Ts = 0.1
    clock = Clock(Ts)
    k = ShiftIndex(clock)
    @variables x(t) y(t)[1:2] us(t) tk(t)
    @parameters tmpl[1:2] = zeros(2) (arrfun::Function)(..)[1:2]
    eqs = [
        D(x) ~ -x                       # continuous carrier
        us(k) ~ Sample(clock)(x)        # sampled input
        tk(k) ~ tk(k-1) + Ts            # discrete time
        y ~ arrfun([us], tmpl, tk)      # SINGLE whole-array equation, one call site
    ]
    @named sys = System(eqs, t, [x; us; tk; y], [tmpl, arrfun])
    ts = TearingState(sys; defer_scalarization = true)
    @test iszero(Graphs.ne(ts.structure.graph))
    ci = MTKTearing.ClockInference(ts)
    MTKTearing.infer_clocks!(ci)
    tss, inputs, cid, id2clock = MTKTearing.split_system(ci)
    MTKTearing.scalarize_tearing_state_eqs!(tss[cid])
    @test !iszero(Graphs.ne(tss[cid].structure.graph))
end

@testset "Alias of a variable shifted in a discrete system" begin
    # The alias `z ~ y` with `y ~ u(k - 1)` eliminates `u` in favour of `Shift(t, 1)(y)`,
    # and the shifted form of the alias target must be built as a shift, not as a
    # differential.
    k = ShiftIndex(t)
    @parameters p = 3.0
    @variables u(t) y(t) z(t)
    @named sys = System([u ~ p, y ~ u(k - 1), z ~ y], t)
    ss = mtkcompile(sys)
    @test length(unknowns(ss)) == 1
    for eq in [equations(ss); observed(ss)]
        @test !MTKBase.isdifferential(eq.lhs)
        @test !MTKBase.isdifferential(eq.rhs)
    end
    # `DiscreteProblem` advances the state one tick during construction, so `y` takes
    # the value of `u` at the initial tick.
    prob = DiscreteProblem(ss, [y => 0.0], (0, 5))
    @test prob[y] == 3.0
    @test prob[z] == 3.0
end

# A function of a whole array which cannot be scalarized, so that the unscalarized form of
# an array variable survives into the compiled system.
combine_array(v) = sum(v)
@register_symbolic combine_array(v::AbstractVector)

@testset "Shifts applied to whole array variables" begin
    # https://github.com/SciML/ModelingToolkit.jl/issues/5169
    k = ShiftIndex(t)
    @variables y(t) ud(t) (xd(t))[1:2]
    # The elements of `xd` are aliased away, so `fullvars` only holds the scalarized
    # elements while the equation for `ud` uses the whole array.
    common_eqs = [y ~ y(k - 1) + 1, xd[1] ~ y, xd[2] ~ 2y]

    @named sys = System([common_eqs; ud ~ combine_array(xd(k - 1))], t)
    @named ref = System([common_eqs; ud ~ xd(k - 1)[1] + xd(k - 1)[2]], t)
    ss = mtkcompile(sys)
    ssref = mtkcompile(ref)

    @test issetequal(unknowns(ss), unknowns(ssref))
    udeq = only(filter(eq -> isequal(eq.lhs, unwrap(ud)), observed(ss)))
    # `xd` is used one tick back, so the observed equation for `ud` must refer to the
    # same shifted variable the unknowns are lowered to.
    prev = only(arguments(udeq.rhs))
    @test issubset(Set(collect(prev)), Set(unknowns(ss)))

    u0 = [y(k - 1) => 0.0, xd(k - 1) => [3.0, 4.0]]
    prob = DiscreteProblem(ss, u0, (0, 5))
    probref = DiscreteProblem(ssref, u0, (0, 5))
    @test prob[ud] == probref[ud]
end

@testset "Shifts applied to whole array variables in a clock partition" begin
    # https://github.com/SciML/ModelingToolkit.jl/issues/5169
    dt = 0.1
    k = ShiftIndex(Clock(dt))
    @variables x(t) y(t) u(t) ud(t) (xd(t))[1:2]
    eqs = [
        xd[1] ~ Sample(dt)(y)
        xd[2] ~ 2 * Sample(dt)(y)
        ud ~ combine_array(xd(k - 1))
        u ~ Hold(ud)
        D(x) ~ -x + u
        y ~ x
    ]
    @named sys = System(eqs, t)
    ci = MTKTearing.infer_clocks!(MTKTearing.ClockInference(TearingState(sys)))
    tss, _, continuous_id, _ = MTKTearing.split_system(ci)
    disc = tss[findfirst(!=(continuous_id), eachindex(tss))]

    # `split_system` shifts the discrete partition forward by one tick, and the
    # unscalarized `xd` must be shifted along with its elements.
    vars = Set{Symbolics.SymbolicT}()
    for eq in equations(disc)
        SU.search_variables!(vars, eq; is_atomic = MTKBase.OperatorIsAtomic{SU.Operator}())
    end
    @test unwrap(xd) in vars
    @test !(unwrap(xd(k - 1)) in vars)
end

struct ClockRecordLeaf
    x::Real
    y::Real
end
struct ClockRecordNested
    x::Real
    f::ClockRecordLeaf
end
@symstruct ClockRecordLeaf
@symstruct ClockRecordNested
clock_record_leaf_fn(p::ClockRecordLeaf) = p.x + p.y
clock_record_nested_fn(n::ClockRecordNested) = n.x
@register_symbolic clock_record_leaf_fn(p::ClockRecordLeaf)
@register_symbolic clock_record_nested_fn(n::ClockRecordNested)

@testset "A record used whole shares a clock with its projections" begin
    @variables z(t) zd(t) w1(t) w2(t) p(t)::ClockRecordLeaf n(t)::ClockRecordNested
    clock = Clock(0.1)
    function inferred_domains(eqs)
        @named sys = System(eqs, t)
        ci = MTKTearing.infer_clocks!(MTKTearing.ClockInference(TearingState(sys)))
        return Dict(ci.ts.fullvars .=> ci.var_domain)
    end
    sampled = [D(z) ~ -z, zd ~ Sample(clock)(z)]

    @testset "leaf" begin
        domains = inferred_domains([sampled; w1 ~ clock_record_leaf_fn(p) + zd; w2 ~ p.x])
        @test domains[unwrap(p)] == clock
        @test domains[unwrap(p.x)] == clock
        @test domains[unwrap(w2)] == clock
    end
    @testset "sub-record" begin
        domains = inferred_domains(
            [sampled; w1 ~ clock_record_nested_fn(n) + zd; w2 ~ clock_record_leaf_fn(n.f)])
        @test domains[unwrap(n)] == clock
        @test domains[unwrap(n.f)] == clock
        @test domains[unwrap(w2)] == clock
    end
    @testset "sub-record on a conflicting clock" begin
        @test_throws "multiple associated clocks" inferred_domains(
            [sampled; w1 ~ clock_record_nested_fn(n) + zd; w2 ~ clock_record_leaf_fn(n.f) + z])
    end
end

@enum NoResidualMode NoResidualOff NoResidualOn
no_residual_pick(x) = x > 0.5 ? NoResidualOn : NoResidualOff
no_residual_value(m::NoResidualMode) = Float64(Int(m))
@register_symbolic no_residual_pick(x)::NoResidualMode
@register_symbolic no_residual_value(m::NoResidualMode)

@testset "Equations without a residual" begin
    @variables x(t) y(t) m(t)::NoResidualMode n(t)::NoResidualMode a(t)::Any

    @testset "are kept as written" begin
        @named sys = System([D(x) ~ -x, m ~ no_residual_pick(x), y ~ a, 2y ~ x], t)
        eqs = equations(TearingState(sys; sort_eqs = false))
        @test isequal(eqs[2].lhs, unwrap(m))
        @test isequal(eqs[3].lhs, unwrap(y))
        @test SU._iszero(eqs[4].lhs)
    end
    @testset "compile as explicit assignments" begin
        @mtkcompile sys = System([D(x) ~ -x, m ~ no_residual_pick(x), n ~ m, a ~ x, y ~ a], t)
        @test issetequal(unknowns(sys), [x])
        @test issetequal([eq.lhs for eq in observed(sys)], [m, n, a, y])
    end
    @testset "error when they have to be solved" begin
        @named sys = System([D(x) ~ -no_residual_value(m), m ~ no_residual_pick(x)], t)
        @test_throws MTKTearing.NoResidualEquationError mtkcompile(sys)
        @named sys = System([D(x) ~ -y, a ~ x, y ~ a], t)
        @test_throws MTKTearing.NoResidualEquationError mtkcompile(sys)
    end
end

@testset "Derivatives of inputs are unknowns of index reduction" begin
    # The value of an input is known; a derivative of an input that index reduction
    # introduces is an unknown, determined by the equations.

    # One joint with inertia J and the output r = L sin(phi) with commanded acceleration
    # acmd; the angle phi and the velocity w are measured (inputs). The torque is the
    # feedback-linearizing control law
    # tau = J * (acmd + L sin(phi) w^2) / (L cos(phi)).
    @parameters J = 2.0 L = 0.5
    @variables phi(t) w(t) alpha(t) tau(t) r(t) rv(t) acmd(t)
    eqs = [D(phi) ~ w, D(w) ~ alpha, J * alpha ~ tau, r ~ L * sin(phi), D(r) ~ rv,
        D(rv) ~ acmd]
    @named sys = System(eqs, t)
    ssys = mtkcompile(sys; inputs = [phi, w, acmd], outputs = [tau])
    @test isempty(unknowns(ssys))
    f = ModelingToolkit.build_explicit_observed_function(
        ssys, [tau]; inputs = [phi, w, acmd])
    p = ModelingToolkit.MTKParameters(ssys, Dict(phi => 0.3, w => 0.7, acmd => 1.1))
    @test only(f(Float64[], [0.3, 0.7, 1.1], p, 0.0)) ≈
          2.0 * (1.1 + 0.5sin(0.3) * 0.7^2) / (0.5cos(0.3))

    # An unused acceleration variable: `D(w) ~ alpha` with `alpha` in no other equation
    @variables beta(t)
    eqs = [D(phi) ~ w, D(w) ~ beta, r ~ L * sin(phi), D(r) ~ rv, D(rv) ~ acmd,
        J * D(D(phi)) ~ tau]
    @named sys = System(eqs, t)
    ssys = mtkcompile(sys; inputs = [phi, w, acmd], outputs = [tau])
    @test isempty(unknowns(ssys))

    # Index reduction requires the derivative of `u`, which no equation determines
    @variables x(t) y(t) u(t)
    @named sys = System([D(x) ~ -x + y, x ~ u], t)
    @test_throws StateSelection.InvalidSystemException mtkcompile(
        sys; inputs = [u], outputs = [y])

    # The equations constrain the value of the input `u`, not only its derivatives
    @named sys = System([D(x) ~ -x, x ~ u, x ~ 2u], t)
    @test_throws StateSelection.ExtraEquationsSystemException mtkcompile(sys; inputs = [u])

    # The equations constrain the derivative of the input: D(u) = -2u
    @named sys = System([D(x) ~ -x + y, x ~ u, x ~ 2u + y], t)
    ssys = mtkcompile(sys; inputs = [u], outputs = [y])
    @test isempty(unknowns(ssys))

    # Inputs whose derivatives are not needed are unaffected
    @variables v(t)
    @named sys = System([D(x) ~ v, D(v) ~ acmd], t)
    ssys = mtkcompile(sys; inputs = [acmd])
    @test issetequal(unknowns(ssys), [x, v])

    # The measured angle q and velocity qd are inputs equal to the joint variables. The
    # dummy derivative of `D(q) ~ D(phi)`, obtained from `phi ~ q`, is `D(phi)`, a lower
    # order derivative than those of the other differentiated equations. `allow_symbolic`
    # permits the division by `L cos(phi)`, which depends on the variable `phi`.
    @variables q(t) qd(t)
    eqs = [D(phi) ~ w, D(w) ~ alpha, J * alpha ~ tau, r ~ L * sin(phi), D(r) ~ rv,
        D(rv) ~ acmd, phi ~ q, w ~ qd]
    @named sys = System(eqs, t)
    ssys = mtkcompile(sys; inputs = [q, qd, acmd], outputs = [tau], allow_symbolic = true)
    @test isempty(unknowns(ssys))
    f = ModelingToolkit.build_explicit_observed_function(
        ssys, [tau, phi, w]; inputs = [q, qd, acmd])
    p = ModelingToolkit.MTKParameters(ssys, Dict(q => 0.3, qd => 0.7, acmd => 1.1))
    @test f(Float64[], [0.3, 0.7, 1.1], p, 0.0) ≈
          [2.0 * (1.1 + 0.5sin(0.3) * 0.7^2) / (0.5cos(0.3)), 0.3, 0.7]

    # A chain of variables equal to the input
    @variables phi2(t)
    eqs = [D(phi) ~ w, D(w) ~ alpha, r ~ L * sin(phi2), D(r) ~ rv, D(rv) ~ acmd,
        J * D(D(phi)) ~ tau, phi2 ~ phi, phi ~ q, w ~ qd]
    @named sys = System(eqs, t)
    ssys = mtkcompile(sys; inputs = [q, qd, acmd], outputs = [tau], allow_symbolic = true)
    @test isempty(unknowns(ssys))

    # The second derivative of an input in an observed equation and in an equation
    @variables a(t) y(t)
    @named sys = System([D(u) ~ t, a ~ D(D(u))], t, [u, a], []; observed = [y ~ D(D(u))])
    ssys = mtkcompile(sys; inputs = [u])
    f = ModelingToolkit.build_explicit_observed_function(ssys, [a, y]; inputs = [u])
    p = ModelingToolkit.MTKParameters(ssys, Dict(u => 2.0))
    @test f(Float64[], [2.0], p, 3.0) ≈ [1.0, 1.0]

    # A derivative of an input that is an input itself is not an unknown
    @variables z(t)
    @named sys = System([x ~ u^2, D(x) ~ y, z ~ D(u)], t)
    ssys = mtkcompile(sys; inputs = [u, D(u)], outputs = [y])
    @test isempty(unknowns(ssys))
    f = ModelingToolkit.build_explicit_observed_function(ssys, [y]; inputs = [u, D(u)])
    p = ModelingToolkit.MTKParameters(ssys, Dict(u => 3.0, D(u) => 0.5))
    @test only(f(Float64[], [3.0, 0.5], p, 0.0)) ≈ 3.0

    # The derivative of an array-valued input occurs as a whole
    squared_norm(a) = sum(abs2, a)
    @register_symbolic squared_norm(a::AbstractVector)
    @variables ua(t)[1:2] ya(t)
    @named sys = System([D(ua) ~ 2ua, ya ~ squared_norm(D(ua))], t)
    ssys = mtkcompile(sys; inputs = [ua])
    f = ModelingToolkit.build_explicit_observed_function(ssys, [ya]; inputs = [ua])
    p = ModelingToolkit.MTKParameters(ssys, Dict(ua => [3.0, 4.0]))
    @test only(f(Float64[], [[3.0, 4.0]], p, 0.0)) ≈ 100.0

    # The second derivative of an array-valued input whose first derivative is an input
    @variables qa(t)[1:2] za(t)
    @named sys = System([D(D(qa)) ~ 3qa, za ~ squared_norm(D(qa))], t)
    ssys = mtkcompile(sys; inputs = Any[qa, D(qa)])
    f = ModelingToolkit.build_explicit_observed_function(ssys, [za]; inputs = Any[qa, D(qa)])
    p = ModelingToolkit.MTKParameters(ssys, Dict(qa => [1.0, 3.0], D(qa) => [0.0, 4.0]))
    @test only(f(Float64[], [[1.0, 3.0], [0.0, 4.0]], p, 0.0)) ≈ 16.0

    # Only the derivative of `u` is an input; `u` is not determined, as without inputs
    @named sys = System([D(x) ~ D(u)], t)
    ssys = mtkcompile(sys; inputs = [D(u)])
    @test isequal(unknowns(ssys), [x])

    # All differentiated equations of the highest level are deferred: `D(D(x)) ~ 1` and
    # `x ~ u` determine `D(D(u))`, and `D(u)` is a state variable.
    @variables v(t)
    for eqs in ([x ~ u, D(D(x)) ~ 1], [x ~ u, D(x) ~ v, D(v) ~ 1])
        @named sys = System(eqs, t)
        ssys = mtkcompile(sys; inputs = [u])
        @test length(unknowns(ssys)) == 1
    end
end

@testset "Linear systems of dimension 2 solved by Cramer's rule" begin
    # The coefficients depend on the state variable `s`. The determinant
    # sin(s)^2 - (cos(s) + 2)^2 is nonzero, but the first diagonal element, the pivot of an
    # LU factorization without row exchanges, is zero at s = 0.
    @variables s(t) x(t) y(t)
    eqs = [D(s) ~ 1, sin(s) * x + (cos(s) + 2) * y ~ 1, (cos(s) + 2) * x + sin(s) * y ~ 2]
    @named sys = System(eqs, t)
    # Without `cramer_linear_sccs`, the coefficients that depend on `s` exclude the
    # closed-form solution.
    alg = MTKTearing.DefaultReassembleAlgorithm(;
        inline_linear_sccs = true, analytical_linear_scc_limit = 2)
    @test occursin("safe_ldiv", string(observed(mtkcompile(sys; reassemble_alg = alg))))
    alg = MTKTearing.DefaultReassembleAlgorithm(;
        inline_linear_sccs = true, analytical_linear_scc_limit = 2, cramer_linear_sccs = true)
    ssys = mtkcompile(sys; reassemble_alg = alg)
    @test length(unknowns(ssys)) == 1
    @test !occursin("safe_ldiv", string(observed(ssys)))
    f = ModelingToolkit.build_explicit_observed_function(ssys, [x, y])
    p = ModelingToolkit.MTKParameters(ssys, Dict())
    @test f([0.0], p, 0.0) ≈ [2 / 3, 1 / 3]
    sv = 0.7
    A = [sin(sv) cos(sv)+2; cos(sv)+2 sin(sv)]
    @test f([sv], p, 0.0) ≈ A \ [1.0, 2.0]
end

# Adapted from the tests of JuliaComputing/StateSelection.jl#191.
differential_unknowns(csys) = Set(u for (u, eq) in zip(unknowns(csys), equations(csys))
                                  if ModelingToolkit.isdiffeq(eq))

@testset "State priorities do not force additional differentiation" begin
    # `vB` has no derivative in the Pantelides prolongation. A priority must not add a
    # derivative only to make that algebraic variable a candidate.
    @variables s(t) v(t) a(t) sB(t) [state_priority = 50] vB(t) [state_priority = 50]
    @parameters c = 1.0 k = 2.0
    eqs = [D(s) ~ v, D(v) ~ a, a ~ -k * s, sB ~ s - c, vB ~ D(sB)]
    @named sys = System(eqs, t)
    for symbolic in (false, true)
        compiled = mtkcompile(sys; allow_symbolic = symbolic)
        states = differential_unknowns(compiled)
        @test length(states) == 2
        @test vB ∉ states
        prob = ODEProblem(compiled, [s => 1.0, v => 0.0, a => -2.0, sB => 0.0, vB => 0.0],
            (0.0, 0.1))
        sol = solve(prob, Rodas5P(); abstol = 1e-9, reltol = 1e-9, saveat = 0.01,
            initializealg = SciMLBase.CheckInit())
        @test SciMLBase.successful_retcode(sol)
        @test sol[s] ≈ cos.(sqrt(2) .* sol.t) atol = 1e-7
        @test sol[sB] ≈ sol[s] .- 1 atol = 1e-7
    end
end

@testset "State priorities do not select variables of non-invertible coordinate maps" begin
    @variables x(t) v(t) y(t) [state_priority = 50]
    @testset "Constant branch of a piecewise coordinate" begin
        @named sys = System([D(x) ~ 1, y ~ ifelse(x > 0.5, x, 0.5)], t)
        compiled = mtkcompile(sys; allow_symbolic = true)
        @test issetequal(differential_unknowns(compiled), [x])
        prob = ODEProblem(compiled, [x => 0.0, y => 0.5], (0.0, 1.0))
        sol = solve(prob, Rodas5P(); abstol = 1e-10, reltol = 1e-10, saveat = 0.01,
            initializealg = SciMLBase.CheckInit())
        @test SciMLBase.successful_retcode(sol)
        @test sol[x] ≈ sol.t atol = 1e-8
        @test sol[y] ≈ max.(sol.t, 0.5) atol = 1e-8
    end
    @testset "Oscillator observed through a squared coordinate" begin
        @named sys = System([D(x) ~ v, D(v) ~ -x, y ~ x^2], t)
        compiled = mtkcompile(sys; allow_symbolic = true)
        @test issetequal(differential_unknowns(compiled), [x, v])
        prob = ODEProblem(compiled, [x => 1.0, v => 0.0, y => 1.0], (0.0, 2.0))
        # The saved time points include the zero of the derivative of y with respect to x.
        sol = solve(prob, Rodas5P(); abstol = 1e-10, reltol = 1e-10,
            saveat = sort!(unique!([collect(0.0:0.01:2.0); pi / 2])),
            initializealg = SciMLBase.CheckInit())
        @test SciMLBase.successful_retcode(sol)
        @test sol.t[end] == 2.0
        @test sol[x] ≈ cos.(sol.t) atol = 1e-8
        @test sol[y] ≈ cos.(sol.t) .^ 2 atol = 1e-8
    end
end

@testset "Equal state priorities preserve the Cartesian pendulum" begin
    @variables x(t) y(t) z(t) w(t) T(t)
    @parameters g = 9.81 L = 1.0
    eqs = [D(x) ~ z, D(y) ~ w, D(z) ~ T * x, D(w) ~ T * y - g, x^2 + y^2 ~ L^2]
    @named sys = System(eqs, t)
    # The structural pass is compared before reassembly, so that equal sizes of the
    # compiled systems cannot hide additional differentiation.
    # `mtkcompile` always passes a priority function, so the baseline is the selection
    # with priority zero for all variables.
    baseline_ts = TearingState(sys)
    baseline_result, _ = StateSelection.dummy_derivative_graph!(baseline_ts;
        state_priority = _ -> 0)
    for priority in (nothing, 1, 50)
        ts = TearingState(sys)
        result, _ = StateSelection.dummy_derivative_graph!(ts;
            state_priority = priority === nothing ? nothing : _ -> priority)
        @test isequal(collect(ts.structure.eq_to_diff), collect(baseline_ts.structure.eq_to_diff))
        @test isequal(collect(ts.structure.var_to_diff), collect(baseline_ts.structure.var_to_diff))
        @test count(x -> x isa StateSelection.SelectedState, result.var_eq_matching) == 2
        priority === nothing && continue
        @test isequal(collect(result.var_eq_matching), collect(baseline_result.var_eq_matching))
    end
end

@testset "A state priority selects the state variable among coupled candidates" begin
    @variables x(t) y(t) [state_priority = 50] w(t)
    @named sys = System([D(x) ~ -x, x^3 + y ~ 0, D(y) ~ w], t)
    compiled = mtkcompile(sys)
    @test issetequal(differential_unknowns(compiled), [y])
    prob = ODEProblem(compiled, [x => 1.0, y => -1.0, w => 3.0], (0.0, 0.1))
    sol = solve(prob, Rodas5P(); abstol = 1e-10, reltol = 1e-10, saveat = 0.01,
        initializealg = SciMLBase.CheckInit())
    @test SciMLBase.successful_retcode(sol)
    @test sol[x] ≈ exp.(-sol.t) atol = 1e-8
    @test sol[y] ≈ -exp.(-3 .* sol.t) atol = 1e-8
end
