@testset "Typed state-chart check" begin
    @test @inferred(MTKTearing.state_chart_regular(1.0,0.0,"q",1e-8))
    @test @inferred(MTKTearing.state_chart_regular(1f0,0f0,"q",1f-8))
    @test_throws r"state chart for q singular at t=0.25" MTKTearing.state_chart_regular(0.,0.25,"q",1e-8)
    @test_throws r"state chart for q singular" MTKTearing.state_chart_regular(NaN,0.,"q",1e-8)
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
    @variables x(t) q(t) [state_priority=20]
    for coordinate in (x^2,ifelse(x>0.5,x,0.5)), checked in (false,true)
        @named sys = System([D(x) ~ 1,q ~ coordinate],t)
        compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinant") match_mode=:all mtkcompile(sys;
            preferred_states_threshold=10,balanced_preferred_states=true,
            always_states_threshold=20,check_state_charts=checked,allow_symbolic=true)
        @test any(v -> isequal(v,q), unknowns(compiled))
        prob = ODEProblem(compiled,[x=>0.,q=>(isequal(coordinate,x^2) ? 0. : 0.5)],(0.,1.))
        if checked
            @test !isempty(MTKBase.get_assertions(compiled))
            @test_throws r"state chart for .* singular at t=" solve(prob,Rodas5P();
                initializealg=SciMLBase.CheckInit())
            regular = ODEProblem(compiled,[x=>1.,q=>1.],(0.,0.01))
            du = similar(regular.u0)
            @inferred regular.f(du,regular.u0,regular.p,0.)
            @test all(isfinite,du)
        else
            # A disabled check contributes no assertion and no chart exception.
            @test isempty(MTKBase.get_assertions(compiled))
            err = try
                solve(prob,Rodas5P();maxiters=1000,initializealg=SciMLBase.CheckInit())
                nothing
            catch e
                e
            end
            @test err === nothing || !occursin("state chart for",sprint(showerror,err))
        end
    end
end

@testset "Always check detects a later coordinate singularity" begin
    @variables x(t) v(t) q(t) [state_priority=20]
    @named sys = System([D(x)~v,D(v)~-x,q~x^2],t)
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinant") mtkcompile(sys;
        preferred_states_threshold=10,balanced_preferred_states=true,
        always_states_threshold=20,allow_symbolic=true)
    prob = ODEProblem(compiled,[x=>1.,v=>0.,q=>1.],(0.,2.))
    @test_throws r"state chart for .* singular at t=1\.57" solve(prob,Rodas5P();
        abstol=1e-11,reltol=1e-11,initializealg=SciMLBase.CheckInit())
end

@testset "Certificate requires regularity on both sides" begin
    @variables x(t) q(t) [state_priority=20]
    @named sys = System([D(x)~1,q^2~x],t)
    preferred = @test_logs (:info,r"not provably invertible") mtkcompile(sys;
        preferred_states_threshold=10,balanced_preferred_states=true)
    @test any(e -> isequal(e.lhs,D(x)),equations(preferred))
    compiled = @test_logs (:warn,r"Always state chart.*Jacobian determinant") mtkcompile(sys;
        preferred_states_threshold=10,balanced_preferred_states=true,
        always_states_threshold=20,allow_symbolic=true)
    prob = ODEProblem(compiled,[x=>0.,q=>0.],(0.,1.))
    @test_throws r"state chart for .* singular at t=" solve(prob,Rodas5P();
        initializealg=SciMLBase.CheckInit())
end
