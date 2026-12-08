A balanced prototype works for certified affine coordinates in the core tests.
It is opt-in through balanced_preferred_states=true and an integer threshold.
It adds the defining equation's derivative together with the coordinate derivative.
The copy example needs one extra equation to expose the requested state.
That extra equation is redundant mathematically, but does not add a state.
A flat piecewise coordinate loses information and must not replace its source.
A squared coordinate becomes singular when the source passes through zero.
The prototype falls back to default selection for both nonlinear maps.
Initial-point checks cannot protect against a singularity encountered later.
General nonlinear promotion and global rank guarantees remain outside this prototype.

This records the initial prototype. See [the current promotion design](preferred-state-promotion.md)
for the surplus guard, block certificates and mandatory-chart checks.

## Root causes and counts

Counts below include all original equations and all derivative variables; E/U
means equations/unknowns, S means independent selected states. These are the
minimal unreduced fixtures, before alias elimination; frontend elimination can
change the displayed counts. Old-path counts follow the removed algorithm and
its incidence graph, rather than rerunning the historical dependency environment.

| Case | Original E/U/S | Old after prolongation E/U/S | Balanced policy E/U/S |
| --- | --- | --- | --- |
| x'=-x, y=x | 2/3/1 | 3/4/1 | 3/4/1 |
| x'=1, y=ifelse(x>0.5,x,0.5) | 2/3/1 | 3/4/1 structurally | 2/3/1 (fallback) |
| x'=v, v'=-x, y=x² | 3/5/2 | 4/6/2 structurally | 3/5/2 (fallback) |
| s'=v, v'=-2s, sB=s-c | 3/5/2 | 4/6/2 | 4/6/2 |
| Two planar oscillators, 5q=3x+4z | 5/9/4 | 6/10/4 | 6/10/4 |

Immediately after the old derivative-only insertion, before Pantelides, the
first three E/U counts were 2/4, 2/4 and 3/6: the new derivative had no incident
row. The special present_vars argument nevertheless counted it as a highest
variable. Balanced prolongation never passes that intermediate graph to
Pantelides.

The number of highest-derivative matching unknowns is unchanged by these
prolongations: 2, 2, 3, 3 and 5 respectively. The original coordinate row is
marked differentiated and its derivative takes its place among active matching
rows, so active rows remain 2, 2, 3, 3 and 5. Retaining the original constraint
then requires one dummy per new differentiated row. At the nonlinear singularities,
these structural counts conceal the loss of numeric rank.

(a) The removed code created y' with no incident equation and told Pantelides to
count it as present anyway. y therefore ceased being an algebraic matching
candidate. The y=x row could no longer match a highest variable and was
prolonged to y'=x'. This is an unnecessary prolongation for solving the original
ODE, but necessary to make y a candidate under this representation. The old
example solved correctly: it is not evidence of equation imbalance or bad
codegen. One dummy is chosen for the one prolonged row, preserving one state.
Calling all extra differentiation an error would rule out the requested feature.
The balanced version makes exactly that same necessary row explicit, without a
temporarily disconnected derivative or a special present_vars exception.

(b) On the flat branch, differentiating the constraint yields y'=0. The column
that would determine x' through the coordinate has coefficient zero. Structural
incidence is a union of branch possibilities and cannot certify numeric rank.
If y is integrated and x is reconstructed from y=0.5, x is undetermined throughout
the flat branch. The earlier successful solve returning x=0 forever is consistent
with this loss of information, not a valid integration of x'=1. Equation counts
are balanced but the chosen chart is invalid. Branch nonsmoothness is a second
problem at the transition; no choice of which single defining row to prolong
repairs a locally constant coordinate. There is no evidence in the supplied
regression that the derivative/code generator itself is wrong.

(c) Differentiation gives y'=2xv. Retaining y as a state requires recovering x
using y=x²; that inverse has two branches and is not differentiable at x=0.
Along x=cos(t), v=-sin(t), its Jacobian vanishes at pi/2. Starting from x=1 is
locally regular, so an initial-point rank test passes. The Unstable result at
the crossing is a numerical coordinate singularity, not an equation-count or
solver implementation defect. A solver cannot integrate through an invalid chart
merely by reducing tolerance.

## Design and limits

The experiment adds `balanced_preferred_states=false` to the transformation-state
entry point. The existing threshold still controls eligibility and enables block
priority selection. Default behavior is unchanged. For each preferred base variable
without a derivative, inspect incident rows in increasing incidence size and then
row index. Accept only a constant-coefficient affine row with nonzero coefficients
whose other unknowns are already differentiated base variables. Reject rows that
would require a second new derivative or differentiation of a dynamics row.
Create the preferred derivative, then differentiate that row once. Ordinary
Pantelides and the existing block dummy selector handle everything afterwards.
There is no artificial presence override. Nonlinear and uncertified rows fall
back silently, consistent with best-effort preferences.

The core uses the exact integer Jacobian callback as its certificate. The MTK
backend uses linear expansion in every incident unknown and requires finite real
constant coefficients. Thus offsets and constant rotations can be certified even
when absent from the homogeneous integer subsystem matrix. Parameters not resolved
to constants are conservatively rejected. Selection still decides which original
coordinate becomes a dummy; the prototype does not force every preferred coordinate
to survive competing priorities or dependent rows.

Each accepted row adds exactly one equation and one unknown. In a regular ODE with
an invertible selected affine chart, eliminating one dummy per prolonged row
preserves state dimension and gives an explicit ODE (or a regular index-1 DAE
before algebraic elimination). This is not a general proof: balanced counts do not
imply rank, independent rows, consistency, or index 1. A higher-index input remains
subject to ordinary index reduction. Mutually dependent coordinates can still be
rank deficient, and arbitrary multi-coordinate transformations require a block
rank certificate. Very small nonzero floating coefficients can still produce poor conditioning;
this prototype has no scaled numerical rank tolerance for certified rows.
The prototype intentionally does not prolong minimal nonlinear
subsystems or search chains of definitions. "Never over-differentiates" holds only
in the narrow sense of at most one prolongation per accepted defining row, not
minimal differentiation across all equivalent representations.

## Initial-point safety and PR 164

Fetched pull/164/head at 4aceb54e2782677c0382e79e58165661d48d39ec and read its
selection and initial-point evaluation changes. It supplies a numjac callback,
row-equilibrates the initial Jacobian, and reorders rank-deficient dummy choices
using numerically independent columns in priority order. It also avoids solvable
edges whose coefficient evaluates to zero initially. This can protect the flat
branch at x(0)=0 and the square at x(0)=0, provided it can reconstruct an alternate
regular selection and initialization values are available. It cannot protect the
square starting at x=1 against a later zero crossing.

It composes conceptually with explicit balanced prolongation: numerical checks
must run after the new rows exist. It does not compose by merely cherry-picking:
its selection hook targets the earlier SCC path, while #191 enables whole-block
selection. The numjac rank check and candidate widening would also have to be
wired into priority_dummy_derivatives!, and cached initial evaluations must cover
new derivatives. No PR 164 code is copied into this prototype. Global affine
certification plus fallback is cheaper and stronger for these particular cases;
dynamic chart switching would be needed for general nonlinear coordinates.

## Validation

Core suite: 245 assertions passed, including 30 new balanced-promotion assertions.
The new copy, relative displacement and rotated-position fixtures each verify
exactly +1 equation/+1 unknown, preferred selection, preserved state count, full
rank of the remaining linear solve, and RK4 reconstructed trajectories agreeing
with the default to absolute tolerance 1e-10 over [0,1]. The rotation uses the
orthogonal row (3/5,4/5); the remaining Cartesian position supplies its complement.
The core relative displacement represents deviations from the constant offset.

MTK tests additionally exercise a literal offset sB=s-1 and a literal planar
rotation, comparing all model variables with the default using Rodas5P at solver
tolerances 1e-11 and comparison tolerances 1e-8 over [0,2]. Existing nonlinear
regressions now opt into balanced selection and check unchanged equations/states
and analytic trajectories, including the later square-coordinate singularity.
Both full suites passed on Julia 1.13.3 with the task-local depot. MTK emitted
warnings for redundant initialization conditions, but every test completed.

| Validation | Outcome | Trajectory comparison |
| --- | --- | --- |
| StateSelection full Pkg.test | Pass, 245 assertions | New affine fixtures: atol 1e-10 |
| ModelingToolkitTearing full Pkg.test | Pass | Includes Enzyme tests |
| MTK copy, offset spring, planar rotation | Pass, 19 assertions | atol=rtol=1e-8; solver tolerances 1e-11 |
| MTK piecewise and squared coordinate regressions | Pass, 52 assertions across both modes | Analytic trajectories atol 1e-8 |

Commands used (from repository root):

```sh
JULIA_DEPOT_PATH="$TMPDIR/depot:" julia --project -e 'using Pkg; Pkg.test()'
JULIA_DEPOT_PATH="$TMPDIR/depot:" julia --project=lib/ModelingToolkitTearing -e 'using Pkg; Pkg.develop(path=pwd()); Pkg.test()'
```

The temporary Pkg.develop source entry and subpackage manifest were excluded from
the commit. No global packages or repository publication were needed.

## Step 2: promotion planning and diagnostics

Promotion is now planned without mutating the derivative graph. An incremental
full-row matching reserves proposed state variables as unmatched, in decreasing
priority order. If removing a candidate prevents an augmenting path for its row,
the corresponding structural block is saturated and that candidate is surplus.
This is stronger than counting freedom across a connected component: an unrelated
velocity cannot justify two preferred copies of the same position. Ties retain
the lower variable index. This guard is structural, not a numeric rank proof.

Each eligible algebraic preference skipped by the planner receives one diagnostic
with its variable name and one of `surplus`, `not differentiable`, or
`not provably invertible`. Variables already differentiated need no promotion.
The threshold adapter remains localized for the later selection-level change.
