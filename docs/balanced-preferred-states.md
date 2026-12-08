# Balanced promotion design

Ordinary Pantelides reduction runs before promotion planning, exposing hidden
higher-index constraints. Candidate definitions are searched in increasing
incidence size. A candidate source must be a base variable with exactly one
existing derivative; this avoids creating a higher-order chain while prolonging
only once.

The surplus guard reserves unmatched variables using augmenting paths on the
ordinarily reduced incidence graph. Plans are considered in descending priority
order. Outputs and proof-required spectators consume freedom; a saturated block
rejects the lower-priority chart before any preference-induced differentiation.
When an exact integer Jacobian is available, dependent coordinate rows are also
rejected by an exact rank check. This is a greedy policy, not a maximum-weight
search over all possible charts.

A certificate contains output definitions, source pivots and required spectators.
Pivots are searched in increasing user-priority order; existing always states
cannot be sacrificed. Coupled certificates are atomic. Constant-affine charts do
not pin or reserve spectators: their coefficients are independent of the state.
This permits simultaneous preferences such as `q5=x+z` and `q6=x-z`.

A joint-affinity proof uses strict linear expansion, requiring every coefficient
and the final remainder to be free of all source and output coordinates. A
syntactic smooth-operation check prevents derivative rules from hiding jumps.
For each retained spectator value in the expression's domain, constant nonzero
source and output determinants then establish an invertible affine chart. The
proof does not establish arbitrary function domains or parameter nonzero facts.

Dummy selection protects every accepted output, every required spectator and
all of their derivative-chain members. Source pivots receive the lowest priority.
Thus a different user priority cannot substitute an uncertified partial chart for
an accepted block. Selection is checked afterward: every missing output is
reported, mandatory omissions error, and an incomplete preferred chart is
removed as a whole by selecting its new derivatives as dummies. This is a defensive
fallback, unreachable for regular systems satisfying the current guard and
certificate invariants; it protects against backend or invariant failures.

Mandatory uncertified rows are searched as coupled blocks too. A planar forced
block with spectator-dependent coefficients can use its complete determinant
even when the available proof cannot establish a constant determinant. Ambiguous
forced blocks error rather than silently checking unrelated scalar pivots.

Runtime checks use registered concrete scalar functions through MTK assertions.
The source and output determinants are tested separately; their ratio could hide
an output-side zero. Checks preserve existing user assertions and pass NaN through
to normal solver rejection. They carry no runtime closure or abstract captured
state. The numeric guard lives in a Base-only runtime file, separate from symbolic
registration. Generated RHS expressions still reference
`ModelingToolkitTearing.state_chart_regular`; standalone deployment must supply the
runtime definitions and assertion helpers explicitly. Pure sparsity tracers
lacking primal predicates require checks disabled.

The invariants preserve equation/unknown balance for admitted charts. They do not
prove arbitrary DAE regularity, minimal index reduction, numerical conditioning,
or successful initialization. Unsupported charts, constrained spectators and
limited scalar/planar searches can cause conservative rejection. Runtime checks
observe RHS evaluations and cannot guarantee detection between evaluations.
