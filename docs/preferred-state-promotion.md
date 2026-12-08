Balanced promotion plans extra derivatives before changing the reduced system.
Surplus preferences are dropped in priority order within saturated structural blocks.
Skipped preferences receive a diagnostic naming the variable and the reason.
The original certified-affine path remains available and opt-in.
Joint-angle planar rotations can be certified as coupled coordinate blocks.
The angle is retained so the certified rotation stays a valid coordinate change.
An always request can force an uncertified chart and emits its Jacobian expression.
Optional generated assertions stop the tested singular charts with a clear error.
The scalar checks and checked generated right-hand sides pass inference checks.
A real trimmed executable could not be built because this Julia lacks juliac.

## API and integration boundary

Until the selection-level change is merged, use:

```julia
mtkcompile(sys; balanced_preferred_states=true,
    preferred_states_threshold=10, always_states_threshold=20,
    check_state_charts=true, state_chart_tolerance=sqrt(eps(Float64)))
```

The always threshold is a temporary adapter, isolated in the planner. It requires
balanced promotion, a preferred threshold and a priority function. The upcoming
selection-level integration should replace eligibility and `forced(v)` predicates;
it need not change the structural guard or certificate/backend interfaces. No
step-1 branch has been merged or rebased here.

## Step 2: structural planning

Candidate definitions are inspected in increasing incidence size, with equation
index breaking ties. All other unknowns must already be differentiated base
variables; otherwise promotion would violate the one-new-unknown requirement.
Ordinary Pantelides reduction runs first to expose hidden higher-index constraints.
The planner then computes certificates and reserves state freedom before any
preference-induced `var_derivative!` or `eq_derivative!` call.

The surplus guard starts with a full row matching on that ordinarily reduced incidence graph.
In descending priority order it forbids matching each proposed state variable. If
that variable owned a row, an augmenting path must rematch that row. Failure means
the alternating structural block has exhausted its free variables. The proposed
chart is rejected and the previous matching restored. This tests freedom in the
saturated block, rather than adding up unrelated freedom in a connected component.
In particular, an unrelated velocity state cannot justify two copies of one
position. Equal priorities use variable index for deterministic behavior.

Spectators required by a certificate are reserved as well; their freedom cannot
be borrowed again by a competing chart. This is conservative: a constrained
spectator or a different choice of source pivots may permit a chart that this
planner rejects. It can also reject independent scalar affine preferences whose
separate certificates retain one another's source coordinates. A future joint
certificate search could accept more of these cases; current rejection is safe.

Coupled certificates are atomic: the entire chart is reserved or rejected.
Their ordering uses the least preferred member's priority, so a weakly preferred
member cannot borrow a strongly preferred member's priority. This is a greedy
policy, not a maximum-weight search over overlapping possible charts. A rejected
always request errors; an ordinary preference retains default selection.

Each skipped algebraic preference logs one `@info` naming the variable and one
reason: `surplus`, `not differentiable`, or `not provably invertible`. A variable
already differentiated requires no promotion. Accepted charts then add one new
unknown and one differentiated equation per promoted coordinate, followed by
ordinary Pantelides and block dummy selection.

## Step 3: certificates and runtime checks

The inexpensive constant-coefficient affine certificate is preserved. The wider
backend checks scalar and planar blocks jointly affine in source pivots and new
coordinates; coefficients may depend on spectator states. It proves both Jacobian
determinants simplify to finite nonzero real constants. Checking both sides avoids
incorrectly certifying `q^2=x` merely because its derivative with respect to x is
constant. Mixed derivatives exclude expressions that are only separately affine.

For `u=cos(theta)*x-sin(theta)*y`, `w=sin(theta)*x+cos(theta)*y`, the source block
has determinant one for every angle. With theta retained, this gives a global
inverse in x,y for every real theta. The block is differentiated once per row.
Spectators and their derivative chains receive a protected dummy-selection priority so the selector cannot
undo the certificate by eliminating the angle instead of a certified source
pivot. An explicit always coordinate receives priority above ordinary preferences;
selection is checked afterward and errors if the request could not be honored.

The implementation deliberately does not infer that an arbitrary symbolic
parameter is nonzero. A determinant depending on an unproved parameter falls
back under prefer, or uses the warned/checked always path. Constants must be
finite and nonzero; this does not constitute a condition-number bound.

For an uncertified always chart, compilation warns with the source/preferred
Jacobian determinant ratio. MTK's existing assertions normally return NaN on
failure, so the generated condition calls a registered, concrete scalar function
that throws an ErrorException containing the variable name, time and determinant.
It checks finiteness and `abs(det) > state_chart_tolerance`. The function returns
Bool and captures no runtime environment. The system's assertion map is copied
and explicitly assigned back to the transformation state; existing user assertions
are preserved. With `check_state_charts=false`, no chart assertion is installed.

Checks run during RHS evaluations, including initialization, and provide no event
localization or chart switching. For the oscillator squared chart, the default
tolerance stopped the tested solve at t=1.5707963207070716 with determinant magnitude
1.2715271778603988e-8, near the pi/2 singularity. A looser 1e-3 tolerance stopped
at t=1.570296966164259, as expected. A successful solve is not promised with checks
disabled; incorrect chart dynamics or a solver failure are accepted in that mode.

## Validation and limitations

The StateSelection suite passed all 259 assertions. Targeted MTK tests
cover a joint-angle rotation against the unpreferred reference at 1e-8, initial
singularities of x^2 and the flat ifelse, disabled checks, and a later squared
coordinate singularity at the default determinant tolerance. The core guard regression checks priority ordering and
ensures unrelated state freedom cannot hide a saturated coordinate block.

Float32 and Float64 scalar calls pass `@inferred`; checked generated RHS calls for
both scalar failure models also pass `@inferred` at regular points and return
finite values. Thus the actual codegen path, not just an isolated helper, has been
checked for inferred return types. This is not a full JET analysis of MTK or a
proof of safe trimming. No juliac executable or installed juliac driver script
was found in the Julia 1.13.3 distribution, so no real trimmed build was possible.

Remaining risks: symbolic proof assumes the model expressions have a defined
domain; arbitrary function domains are not proven. Only scalar and planar blocks
are searched, and not every invertible nonlinear map is recognized. Structural
matching is not numerical rank or index certification. Assertions can only inspect
RHS evaluations and cannot guarantee detection of every between-step singularity
or prevent a separate failure while reconstructing algebraic values. The absolute
determinant tolerance depends on equation scaling. Parameter nonzero proofs and
larger charts need additional interfaces. Step 1's selection levels still need to
be merged and adapted without a rebase; hard never levels must exclude certificates
that require a forbidden spectator before applying these protected priorities.


## Final results

| Check | Result |
| --- | --- |
| StateSelection full Pkg.test | Passed, 259 assertions |
| ModelingToolkitTearing full Pkg.test | Passed, including Enzyme and all new charts |
| Joint-angle rotation, with soft negative angle priority | Passed, 9 assertions; all five trajectories agree at atol=rtol=1e-8 |
| Always x^2 / flat ifelse, checks on and off | Passed, 18 assertions; checked solves throw clearly, unchecked solves throw no chart error |
| Later oscillator chart singularity, default check tolerance | Passed, 2 assertions; stops near pi/2 with named chart error |
| Regularity on both sides of q^2=x | Passed, 4 assertions; prefer falls back, always check catches singular ratio |
| Float32/Float64 scalar check and checked generated RHS | Inferred successfully; regular RHS outputs finite |
| Structural surplus and diagnostic regressions | Passed, including hidden higher-index constraints and retained-spectator budget |
| Real juliac --trim=safe executable | Not run: installed Julia has no juliac executable or driver |

The new MTK chart file contains 37 passing assertions, plus generated RHS inference
checks. Existing redundant-initialization warnings occurred during the suites;
no tests failed in the final runs. An early runtime-check test caught an assertion
map update bug; the corrected version explicitly updates the transformation state's
system and is covered by checked solve and assertion-retention tests.

Commands from the repository root:

```sh
JULIA_DEPOT_PATH="$TMPDIR/depot:" julia --project -e 'using Pkg; Pkg.test()'
JULIA_DEPOT_PATH="$TMPDIR/depot:" julia --project=lib/ModelingToolkitTearing -e 'using Pkg; Pkg.develop(path=pwd()); Pkg.test()'
```

Temporary development source entries and the subpackage manifest were excluded
from the commits. The prototype was already reachable on the required task branch;
its message was amended without changing its tree to use the exact requested
trailers. Nothing was pushed or posted. Step 1 remains separate for a later merge.
