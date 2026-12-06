# Verification

**Date:** 2026-12-06 (Asia/Shanghai)

- Lean: 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc (Windows x86-64).
- Mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Source: lean/GRHParity.lean.
- SHA-256: 1a6d0d31e84bc3323e83e2c29030adc8b918f0938e065d3983a6b750f6c3a573
- Result: lake env lean checked this exact supplement file against the matching local Mathlib build and exited with status 0. The run reused the baseline Lean environment and compiled the needed Mathlib trigonometric series module from its pinned source.

The axiom report for each of the five exported checks was exactly propext, Classical.choice and Quot.sound:

- GoldbachGRHParity.exists_reflected_model_logarithmic
- GoldbachGRHParity.SeparatedTargets.blockWeight_zero_convolution
- GoldbachGRHParity.candidate14_exact
- GoldbachGRHParity.rejects_below_double
- GoldbachGRHParity.fixed_partner_capacity

The infinite observation estimate, concentration at neighboring targets and analytic GRH transfer are paper-level results.
