# Reflected Goldbach extensions

This code extends the historical weighted-reflection audit with separately
replayable declarations. It uses the same actual source, shell, and arithmetic
progressions as the baseline.

- [WeightedReflectionMargin.lean](../GoldbachChowla/Assembly/WeightedReflectionMargin.lean)
  gives the variable one-sided budget implication. The complete reflected-core
  bound remains a theorem hypothesis.
- [ReflectedVaughanBII.lean](../GoldbachChowla/Assembly/ReflectedVaughanBII.lean)
  gives the exact centered split, fixed Vaughan cutoff and conditional
  connection to the original core. The paper-cutoff interface takes its three
  ordinary estimates and the complete centered bilinear lower bound as premises.
- [RoughPartnerBudget.lean](../GoldbachChowla/Assembly/RoughPartnerBudget.lean)
  handles the squareful correction and the logarithmic partner weight. The
  total rough mass, three-prime mass and signed Möbius mass estimates are
  explicit premises.
- [YWindow.lean](../GoldbachChowla/Reflection/YWindow.lean) collects the actual
  source certificates, detector and grid identities, marked sieve algebra,
  and conditional budget interfaces. The uniform analytic price and remainder
  estimates remain premises.

## Verification

Use Lean 4.35.0 and the Mathlib revision pinned in
[lake-manifest.json](../lake-manifest.json).
From the repository root, build the main library, then replay the extension
sources and their five audit entries in a fresh intermediate directory.

~~~sh
cd lean
lake build GoldbachChowla
cd ..
python lean/scripts/verify_research_extensions.py --scope core --build-dir /path/to/empty-directory
~~~

The verifier accepts an already-built byte-identical source checkout through
--base and an explicit Lean executable through --lean-bin. It checks native
Lake artifact freshness, rebuilds the listed extensions in a separate directory
and records source hashes and audit results. Additional main-library modules
and check entries can be passed with --core-module and --core-audit. The dated 430-module audit remains tied to its
original source snapshot. The existing Type II and remainder verifiers compare
the full source inventory of the checkout supplied for the new run.

The [low-product replay](../../supplements/complete-low-product-20261207/README.md)
can be included by passing --scope all.
## Additional audit entry points

Run the following commands from the core `lean/` directory after building `GoldbachChowla`.

```sh
lake env lean audit/SemiprimeRoughBudgetChecks.lean
lake env lean audit/UnifiedEndpointBudgetChecks.lean
```

`SemiprimeRoughBudget` proves the rough partner rank bound, the distinct-prime factorization of the squarefree rank-two layer, the weighted layer partition, and the normalized conditional lower bound. The input mass and distribution bounds remain hypotheses.

`UnifiedEndpointBudget` proves the exact common-residue endpoint sum, vanishing at prime-square moduli, extraction of the actual endpoint center, and the weighted-budget implication. The analytic error bound for the prime-pair sum remains a hypothesis.

The standalone [finite methods project](../../supplements/finite-methods-20261207/README.md) supplies the reflected Fourier, shape-moment, and congruence checks. Its rational certificates can be replayed independently in Lean and Python.
