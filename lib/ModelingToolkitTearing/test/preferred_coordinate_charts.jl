@testset "Typed state-chart check" begin
    @test @inferred(MTKTearing.state_chart_regular(1.0,0.0,"q",1e-8))
    @test @inferred(MTKTearing.state_chart_regular(1f0,0f0,"q",1f-8))
    @test_throws r"state chart for q singular at t=0.25" MTKTearing.state_chart_regular(0.,0.25,"q",1e-8)
    @test MTKTearing.state_chart_regular(NaN,0.,"q",1e-8)
    @test_throws r"state chart for q singular" MTKTearing.state_chart_regular(Inf,0.,"q",1e-8)
end

@testset "State-dependent planar coordinate block" begin
    @variables x(t) y(t) theta(t) [state_priority=-1] u(t) [state_priority=10] w(t) [state_priority=10]
    @named sys = System([D(x) ~ -x, D(y) ~ -2y, D(theta) ~ 1,
        u ~ cos(theta)*x - sin(theta)*y,
        w ~ sin(theta)*x + cos(theta)*y],t)
    reference = mtkcompile(sys)
    compiled = mtkcompile(sys; preferred_states_threshold=10,balanced_preferred_states=true)
    states(s) = Set(v for (v,e) in zip(unknowns(s),equations(s)) if ModelingToolkit.isdiffeq(e))
    @test u in states(compiled)
    @test w in states(compiled)
    @test theta in states(compiled)
    initial = [x=>1.,y=>2.,theta=>0.,u=>1.,w=>2.]
    sols = map((reference,compiled)) do s
        solve(ODEProblem(s,initial,(0.,2.)),Rodas5P();abstol=1e-11,reltol=1e-11,
            saveat=0.01,initializealg=SciMLBase.CheckInit())
    end
    @test all(SciMLBase.successful_retcode,sols)
    for v in (x,y,theta,u,w)
        @test sols[1][v] ≈ sols[2][v] atol=1e-8 rtol=1e-8
    end
end

@testset "Always charts have optional throwing assertions" begin
    @variables x(t) q(t) [state_priority=100]
    for coordinate in (x^2,ifelse(x>0.5,x,0.5)), checked in (false,true)
        @named sys = System([D(x) ~ 1,q ~ coordinate],t)
        compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinant") match_mode=:all mtkcompile(sys;
            preferred_states_threshold=10,balanced_preferred_states=true,
            check_state_charts=checked,allow_symbolic=true)
        @test any(v -> isequal(v,q), unknowns(compiled))
        prob = ODEProblem(compiled,[x=>0.,q=>(isequal(coordinate,x^2) ? 0. : 0.5)],(0.,1.))
        if checked
            @test length(MTKBase.get_assertions(compiled)) == 1
            @test_throws r"state chart for .* singular at t=" solve(prob,Rodas5P();
                initializealg=SciMLBase.CheckInit())
            regular = ODEProblem(compiled,[x=>1.,q=>1.],(0.,0.01))
            du = similar(regular.u0)
            regular.f(du,regular.u0,regular.p,0.)
            values = @inferred regular.f(regular.u0,regular.p,0.)
            @test values isa Vector{Float64}
            @test values == du
            @test all(isfinite,values)
        else
            # A disabled check contributes no assertion and no chart exception.
            @test isempty(MTKBase.get_assertions(compiled))
            sol = solve(prob,Rodas5P();maxiters=1000,initializealg=SciMLBase.CheckInit())
            @test SciMLBase.successful_retcode(sol) || sol.retcode in
                (SciMLBase.ReturnCode.Unstable,SciMLBase.ReturnCode.DtLessThanMin)
        end
    end
end

@testset "Always check detects a later coordinate singularity" begin
    @variables x(t) v(t) q(t) [state_priority=100]
    @named sys = System([D(x)~v,D(v)~-x,q~x^2],t)
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinant") mtkcompile(sys;
        preferred_states_threshold=10,balanced_preferred_states=true,
        allow_symbolic=true)
    prob = ODEProblem(compiled,[x=>1.,v=>0.,q=>1.],(0.,2.))
    @test_throws r"state chart for .* singular at t=1\.57" solve(prob,Rodas5P();
        abstol=1e-11,reltol=1e-11,initializealg=SciMLBase.CheckInit())
end

@testset "Certificate requires regularity on both sides" begin
    @variables x(t) q(t) [state_priority=50] mandatory(t) [state_priority=100]
    @named sys = System([D(x)~1,q^2~x],t)
    preferred = @test_logs (:info,r"not provably invertible") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true)
    @test any(e -> isequal(e.lhs,D(x)),equations(preferred))
    @named forced = System([D(x)~1,mandatory^2~x],t)
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinants") mtkcompile(forced;
        preferred_states_threshold=50,balanced_preferred_states=true,allow_symbolic=true)
    prob = ODEProblem(compiled,[x=>0.,mandatory=>0.],(0.,1.))
    @test_throws r"state chart for .* singular at t=" solve(prob,Rodas5P();
        initializealg=SciMLBase.CheckInit())
end

@testset "Certificate survives competing source priorities" begin
    @variables x(t) y(t) [state_priority=15] theta(t) u(t) [state_priority=20] w(t) [state_priority=10]
    @named sys = System([D(x)~-x,D(y)~-2y,D(theta)~1,
        u~cos(theta)*x-sin(theta)*y,w~sin(theta)*x+cos(theta)*y],t)
    reference = mtkcompile(sys)
    compiled = mtkcompile(sys;preferred_states_threshold=10,balanced_preferred_states=true)
    states(s) = Set(v for (v,e) in zip(unknowns(s),equations(s)) if ModelingToolkit.isdiffeq(e))
    @test states(compiled) == Set([u,w,theta])
    initial = [x=>1.,y=>2.,theta=>0.,u=>1.,w=>2.]
    sols = map((reference,compiled)) do s
        solve(ODEProblem(s,initial,(0.,2.)),Rodas5P();abstol=1e-11,reltol=1e-11,
            saveat=0.01,initializealg=SciMLBase.CheckInit())
    end
    @test all(SciMLBase.successful_retcode,sols)
    for v in (x,y,theta,u,w)
        @test sols[1][v] ≈ sols[2][v] atol=1e-8 rtol=1e-8
    end
end

@testset "Discontinuous maps retain ordinary coordinates" begin
    @variables x(t) q(t) [state_priority=50]
    for (expression,value) in ((x+floor(x),x->x+floor(x)),
            (x+sign(x),x->x+sign(x)),(ifelse(x>1,x,x+1),x->ifelse(x>1,x,x+1)),
            (x+abs(x),x->x+abs(x)),(x+min(x,1),x->x+min(x,1)))
        @named sys = System([D(x)~1,q~expression],t)
        reference = mtkcompile(sys)
        compiled = @test_logs (:info,r"not provably invertible") mtkcompile(sys;
            preferred_states_threshold=50,balanced_preferred_states=true)
        @test isequal(unknowns(reference),unknowns(compiled))
        @test isequal(equations(reference),equations(compiled))
        sol = solve(ODEProblem(compiled,[x=>-0.25,q=>value(-0.25)],(0.,2.)),Rodas5P();
            abstol=1e-11,reltol=1e-11,saveat=0.01,initializealg=SciMLBase.CheckInit())
        @test SciMLBase.successful_retcode(sol)
        @test sol[x] ≈ sol.t .- 0.25 atol=1e-8
        @test sol[q] ≈ value.(sol[x]) atol=1e-8
    end
end

@testset "Constant determinants still require joint affinity" begin
    @variables x(t) y(t) u(t) [state_priority=50] w(t) [state_priority=50]
    # The second map has determinant one on x>0 but loses the angle's winding.
    # This is a genuine global-injectivity failure, not just a proof-policy test.
    for definitions in ([u~x+y^2,w~y],
            [u~sqrt(2x)*cos(y),w~sqrt(2x)*sin(y)])
        @named sys = System([D(x)~-x,D(y)~-y,definitions...],t)
        ts = MTKTearing.TearingState(sys)
        index(v) = findfirst(isequal(unwrap(v)),ts.fullvars)
        row(v) = only(collect(BipartiteGraphs.𝑑neighbors(ts.structure.graph,index(v))))
        plans = [(index(u),row(u)),(index(w),row(w))]
        pivots = [index(x),index(y)]
        @test iszero(Symbolics.simplify(MTKTearing.coordinate_determinant(ts,plans,pivots)-1))
        @test !MTKTearing.constant_regular_coordinate(ts,plans,pivots)
    end
end

@testset "Both coordinate determinants are checked" begin
    @variables x(t) q(t) [state_priority=100]
    @named sys = System([D(x)~2(t-1),q^2~x],t)
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinants") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true,allow_symbolic=true)
    prob = ODEProblem(compiled,[x=>1.,q=>1.],(0.,2.))
    @test_throws r"state chart for .* singular at t=" solve(prob,Rodas5P();
        abstol=1e-11,reltol=1e-11,tstops=[1.],initializealg=SciMLBase.CheckInit())
end

@testset "User assertions keep their NaN rejection semantics" begin
    @variables x(t) q(t) [state_priority=100]
    @named sys = System([D(x)~1,q~x^2],t;assertions=Dict(x<0.5=>"user bound"))
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinants") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true,allow_symbolic=true)
    @test "user bound" in values(MTKBase.get_assertions(compiled))
    prob = ODEProblem(compiled,[x=>0.1,q=>0.01],(0.,1.))
    sol = solve(prob,Rodas5P();abstol=1e-10,reltol=1e-10,
        initializealg=SciMLBase.CheckInit(),maxiters=10000)
    @test !SciMLBase.successful_retcode(sol)
    @test sol.retcode in (SciMLBase.ReturnCode.Unstable,SciMLBase.ReturnCode.DtLessThanMin)
end

@testset "Mandatory coupled charts check a block determinant" begin
    @variables x(t) y(t) theta(t) u(t) [state_priority=100] w(t) [state_priority=100]
    @named sys = System([D(x)~-x,D(y)~-2y,D(theta)~1,
        u~2cos(theta)*x-sin(theta)*y,w~sin(theta)*x+cos(theta)*y],t)
    reference = mtkcompile(sys)
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinants") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true)
    @test_logs (:warn,r"Always state chart.*Jacobian determinants") @test_throws ArgumentError(
        "Uncertified coupled state charts require allow_symbolic=false to preserve block solving") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true,allow_symbolic=true)
    states(s) = Set(v for (v,e) in zip(unknowns(s),equations(s)) if ModelingToolkit.isdiffeq(e))
    @test states(compiled) == Set([u,w,theta])
    initial = [x=>1.,y=>2.,theta=>0.,u=>2.,w=>2.]
    sols = map((reference,compiled)) do s
        solve(ODEProblem(s,initial,(0.,2.)),Rodas5P();abstol=1e-11,reltol=1e-11,
            saveat=0.01,initializealg=SciMLBase.CheckInit())
    end
    @test all(SciMLBase.successful_retcode,sols)
    for v in (x,y,theta,u,w)
        @test sols[1][v] ≈ sols[2][v] atol=1e-8 rtol=1e-8
    end
end

@testset "Affine pairs preserve both preferences" begin
    @variables x(t) [state_priority=75] z(t) q5(t) [state_priority=50] q6(t) [state_priority=50]
    @named sys = System([D(x)~-x,D(z)~-2z,q5~x+z,q6~x-z],t)
    reference = mtkcompile(sys)
    compiled = mtkcompile(sys;preferred_states_threshold=50,balanced_preferred_states=true)
    states(s) = Set(v for (v,e) in zip(unknowns(s),equations(s)) if ModelingToolkit.isdiffeq(e))
    @test states(compiled) == Set([q5,q6])
    initial = [x=>1.,z=>2.,q5=>3.,q6=>-1.]
    sols = map((reference,compiled)) do s
        solve(ODEProblem(s,initial,(0.,1.)),Rodas5P();abstol=1e-11,reltol=1e-11,
            saveat=0.01,initializealg=SciMLBase.CheckInit())
    end
    @test all(SciMLBase.successful_retcode,sols)
    for v in (x,z,q5,q6)
        @test sols[1][v] ≈ sols[2][v] atol=1e-8 rtol=1e-8
    end
    @named single = System([D(x)~-x,D(z)~-2z,q5~x+z],t)
    compiled_single = mtkcompile(single;preferred_states_threshold=50,balanced_preferred_states=true)
    @test states(compiled_single) == Set([q5,x])
end

@testset "Second-order source fallback is diagnosed" begin
    @variables x(t) z(t) q(t) [state_priority=50] mandatory(t) [state_priority=100]
    @named sys = System([D(D(x))~-x,D(z)~-z,q~x+z],t)
    reference = mtkcompile(sys)
    compiled = @test_logs (:info,r"not differentiable") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true)
    @test isequal(unknowns(reference),unknowns(compiled))
    @test isequal(equations(reference),equations(compiled))
    @named forced = System([D(D(x))~-x,D(z)~-z,mandatory~x+z],t)
    @test_throws r"Always variable .* is not differentiable" mtkcompile(forced;
        preferred_states_threshold=50,balanced_preferred_states=true)
end

@testset "Chart checks support value-carrying automatic differentiation" begin
    derivative = ForwardDiff.derivative(2.) do x
        ifelse(MTKTearing.state_chart_regular(x,0.,"q",1e-8),x^2,NaN)
    end
    @test derivative == 4.
end

@testset "Mandatory nonsmooth charts explain check limitations" begin
    @variables x(t) q(t) [state_priority=100]
    @named sys = System([D(x)~1,q~x+floor(x)],t)
    compiled = @test_logs (:warn,r"smoothness is not established.*determinant checks cannot detect jumps") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true)
    @test isempty(MTKBase.get_assertions(compiled))
end

@testset "Never-level spectators explain chart rejection" begin
    @variables x(t) y(t) theta(t) [state_priority=-100] u(t) [state_priority=50] w(t) [state_priority=50]
    @named sys = System([D(x)~-x,D(y)~-2y,D(theta)~1,
        u~cos(theta)*x-sin(theta)*y,w~sin(theta)*x+cos(theta)*y],t)
    reference = mtkcompile(sys)
    compiled = @test_logs (:info,r"never-level spectator theta\(t\) blocks") (:info,r"never-level spectator theta\(t\) blocks") mtkcompile(sys;
        preferred_states_threshold=50,balanced_preferred_states=true)
    @test isequal(unknowns(compiled),unknowns(reference))
    @test isequal(equations(compiled),equations(reference))
end
