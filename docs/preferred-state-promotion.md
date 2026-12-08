# Preferred state coordinates

State priorities use these levels: never `-100`, avoid `-50`, default `0`, prefer
`50`, and always `100`. With `preferred_states_threshold=50`, priorities steer
selection among derivative candidates exposed by ordinary index reduction.
Without this keyword the existing selection path is unchanged.

To make an algebraic coordinate eligible as a state, opt into balanced promotion:

```julia
mtkcompile(sys; preferred_states_threshold=50,
    balanced_preferred_states=true)
```

Balanced promotion requires a positive integer cutoff no greater than 100 and a
priority function (MTK supplies the latter). It differentiates a coordinate's
constraint once, adding one equation and one unknown. Structural freedom is
reserved first, in priority order. A rejected preference produces an informational
message naming the variable and the reason. Sources with derivative chains longer
than one level are not promoted by this one-step algorithm.

The supported proofs cover constant affine coordinates and scalar or planar
charts affine in their source and output coordinates, with smooth coefficients
that may depend on retained spectator states. A rotation by a joint angle is an
example. Both Jacobian determinants must simplify to finite nonzero constants.
Discontinuous operations, including piecewise expressions, floor and sign, do not
receive this certificate. Unsupported operations conservatively fall back.

Priority at least 100 requests mandatory promotion. An uncertified chart emits a
warning containing its source and output Jacobian determinants. MTK checks both
determinants at RHS evaluations and throws a named chart error for a finite
magnitude at or below `state_chart_tolerance` or for infinity. NaN is left to the
solver's normal step-rejection mechanism so user assertions keep their meaning.

```julia
mtkcompile(sys; preferred_states_threshold=50,
    balanced_preferred_states=true, check_state_charts=false)
```

Uncertified coupled charts require `allow_symbolic=false` (the default) so their
source equations are solved as a block. Symbolic scalar elimination can introduce
removable singular pivots; requesting it for such a chart errors clearly.

Disabling checks permits numerical failure or incorrect dynamics for an invalid
mandatory chart. With checks enabled, the default tolerance is
`sqrt(eps(Float64))`; it is an absolute, equation-scaling-dependent threshold.
Checks do not locate events or switch charts: a singularity entirely between RHS
evaluations can be missed. They check local rank, not smoothness or global
injectivity of an uncertified chart.

MTK enables checks by default. A purely structural backend without generated-code
support defaults to unchecked mandatory promotion and warns; explicitly requesting
checks from such a backend errors. Value-carrying automatic differentiation is
supported. Pure sparsity tracers without numeric `isnan`/`isinf` predicates must
trace an unchecked model; checks need primal values.

See [the design note](balanced-preferred-states.md) for selection invariants.
