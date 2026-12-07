# Preferred-state selection and differentiation

The original `differentiate_preferred!` **can over-differentiate** relative to ordinary
Pantelides. For example, `x' = -x, y = x` is index 1, with one differential state.
Preferring `y` creates an otherwise absent `y'` and marks it present. Pantelides can
no longer match the second equation to `y`, and must differentiate `y = x` although
no index reduction was required. Even `y = 0` alongside an unrelated ODE can trigger
this extra differentiation. Algebraic variables are not necessarily independent
coordinates on the constraint manifold.

This does not prove every such prolongation is invalid. Retaining the original
constraints and choosing one independent dummy per added equation can preserve the
solution manifold and state count. But successful structural matching alone does
not prove analytic rank, independent states, consistent initialization, or minimal
index reduction. In particular, an arbitrary preference is not a certificate that
a coordinate change is invertible. The previous implementation had no such bound
or certificate, so we do not claim it always produces a valid system.

The revised option therefore **never creates preferred derivatives**. Ordinary
Pantelides runs first, with the same incidence graph, variable whitelist, filters,
and stopping criterion as the default path. Only dummy selection changes. Thus the
equation/variable prolongation and structural index reduction budget are identical
by construction. An unavailable algebraic coordinate stays unavailable regardless
of priority. This intentionally gives up the earlier promise of promoting every
preferred coordinate. The integer threshold is retained as the opt-in switch for
block selection; its magnitude no longer causes derivative creation.

At each derivative level, block selection chooses independent columns by exact
integer rank when available, otherwise by augmenting paths, and descends through
the chosen columns' integrals. For a regular block with full row rank this selects
one dummy per differentiated equation. Each prolongation adds one constraint and
one dummy; it adds no independent state. As with the default structural algorithm,
numeric singularities and nonlinear rank changes require separate consideration.
This is not a universal analytic well-posedness guarantee for arbitrary DAEs.

The linear regression fixtures check index-1, index-2 and index-3 systems with an
unconstrained decaying mode. Default/opt-in counts of differentiated equations are
respectively 0/0, 1/1 and 3/3; state counts are 2/2, 1/1 and 1/1. Thresholds met by
existing candidates, met only by absent derivatives, and not met are exercised,
with both structural matching and exact integer Jacobians. They compare complete
prolonged equations and derivative maps and verify a full highest-derivative
matching. Solving the remaining square linear system gives an explicit ODE (index
zero); RK4 trajectories agree with the default and the analytic decaying mode.
A joint in mixed coordinates also checks oscillator trajectories against cos(t).
These tests are evidence on regular fixtures, not a proof for nonlinear systems.
The bundled ModelingToolkit tests additionally compare pendulum prolongation maps
and integrate the original and preferred index-reduced pendulum with Rodas5P. An
offset joint checks analytic oscillator trajectories with symbolic solving both
enabled and disabled.

`allow_symbolic` controls a separate downstream solvability decision:
`_check_allow_symbolic_parameter` rejects division by coefficients depending on
unknown variables unless enabled. Preferences cannot override that decision.
The mixing-tank report identifies exactly this gate: the coefficient of `T_t` is
`c*exp(-eps*T0/T)/T^2`, with `c` and `T` both unknowns. `allow_symbolic = true` is
therefore the existing route to permit that division, not a proof of nonvanishing.
For finite real inputs, nonzero `c` and a defined, nonzero `T` make this coefficient
nonzero mathematically; `c != 0` alone does not establish the expression's domain.

There is no positive nonzero-assumption query in this solve gate or StateSelection's
structural interface. MTK's `maybe_zeros` is an existing negative guard (expressions
that may vanish), not a way to certify unknown-dependent coefficients as nonzero.
We found no existing assumption hook consumed by this path; this is not a claim
about every facility elsewhere in Symbolics. A future implementation would need
nonzero/domain facts propagated from Symbolics/MTK metadata into
`_check_allow_symbolic_parameter`, used by `find_eq_solvables!` and reassembly's
solve decisions. No such MTK changes are made here.
