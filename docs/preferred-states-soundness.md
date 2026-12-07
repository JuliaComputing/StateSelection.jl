# Preferred-state selection and differentiation

The restricted design lets priorities steer dummy-derivative selection among
candidates exposed by ordinary Pantelides. It never creates extra derivatives to
make a preferred algebraic coordinate eligible. Pantelides receives the same
incidence graph, variable whitelist, filters and stopping criterion as the default
path, so the equation/variable prolongation and structural index reduction budget
are identical by construction. The threshold's type and semantics are unchanged;
after type validation its value is currently only checked against `nothing`.
Whether it should become a Boolean or acquire a meaningful numerical value remains
a design decision.

Extra differentiation alone is not evidence of an incorrect system. At
`e524604`, preferring `y` in `x' = -x, y = x`, starting from `x(0) = y(0) = 1`,
differentiates an extra equation but still produces the correct solution:
`x(1) = y(1) = exp(-1)` to `4e-14` in the reviewer's experiment. Retained constraints and independent dummy choices can
preserve the solution manifold and state count.

The reasons for restricting the design are coordinate charts that cease to be
invertible, including nonsmooth or locally constant coordinates. The reviewer
found these failures at `e524604`:

- With `D(x) = 1` and preferred `y ~ ifelse(x > 0.5, x, 0.5)`, starting from
  `x(0) = 0`, the old code selects `y` and returns `x(1) = 0.0`, `y(1) = 0.5`
  with retcode `Success`. The correct answers are both `1.0`. The flat branch
  loses information about the evolution of `x`; successful structural matching
  and a successful solver return code do not detect that loss.
- With `D(x) = v`, `D(v) = -x`, preferred `y ~ x^2`, and `x(0) = 1`, `v(0) = 0`,
  the old code selects `y` and aborts as `Unstable` at `t = pi/2`, where
  `dy/dx = 2x = 0`. A squared coordinate cannot distinguish the two signs of `x`
  or provide an invertible chart through that point.

Both are regression tests for the restricted design: the preferred path retains
exactly the default states and equations. Numerical solutions check the full
trajectories against the analytic answers, including crossing the piecewise branch
and continuing through and beyond `pi/2` for the oscillator. These tests do not
rely solely on the solver's return code.

Relative positions and angles can still be selected when their derivatives are
exposed by the joint equations and ordinary Pantelides. Relative velocities are
eligible only if the joint declares their acceleration (`a ~ D(w)`, the MSL
convention). Dyad's Revolute declares `der(phi) = w` but not `der(w)`: this exposes
`phi` as a candidate, but does not by itself expose `w` as a state candidate.
A priority cannot supply that missing acceleration declaration. Selection remains
best effort among eligible candidates, subject to the dummy-derivative rank and
matching requirements.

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
