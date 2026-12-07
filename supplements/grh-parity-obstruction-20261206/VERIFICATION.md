# Lean verification

**Date:** 2026-12-07 (Asia/Shanghai).

- Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Windows x86-64.
- Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Source [lean/GRHParity.lean](lean/GRHParity.lean).
- SHA-256 `a9e210c7e192ed946f997752d48eaebfbf20b787ce91d3ca1e55f3341f4b2ae7`.
- The Lean command below exited with status 0 on this exact source using the built pinned dependency libraries.

From `lean/` at the repository root, run the following commands.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Series Mathlib.Tactic
lake env lean -DwarningAsError=true ../supplements/grh-parity-obstruction-20261206/lean/GRHParity.lean
```

All six named checks reported only `propext`, `Classical.choice` and `Quot.sound`.

- `GoldbachGRHParity.exists_reflected_model_pair_energy_logarithmic`
- `GoldbachGRHParity.exists_reflected_model_logarithmic`
- `GoldbachGRHParity.SeparatedTargets.blockWeight_zero_convolution`
- `GoldbachGRHParity.candidate14_exact`
- `GoldbachGRHParity.rejects_below_double`
- `GoldbachGRHParity.fixed_partner_capacity`

This run covers the finite discrepancy bounds, the separated-block zero-convolution identity and the finite tests listed above. The infinite observation estimate, neighboring-target concentration and analytic transfer remain outside this verification.
