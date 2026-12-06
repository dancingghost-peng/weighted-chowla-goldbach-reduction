# Restricted compensation on the actual Goldbach source

Date **2026-12-06**, Asia/Shanghai.

This supplement proves a finite obstruction to compensating deleted prime-source mass by reducing the original composite loss. It fixes the partner weight and connects the obstruction to the actual arithmetic source in the baseline library. It also contains finite signed-compensation tests and the dyadic one-sided energy criterion used in the three-prime trial window.

## Results obtained

The four modules contain **34 named theorems**. Their mathematical outcomes are

- A one-sided compensation change has zero-class error at least its entire deleted-plus-restored mass.
- The actual nonzero composite source supplies the two short prime divisors needed for that inequality; this property is proved from the original source definition and its existing certified support theorems.
- Signed compensation satisfies explicit detector, high-rank and added-loss constraints, with exact coefficients for all four rank-moment errors.
- The finite dyadic one-sided energy bound implies the stated trial-window lower bound. Eight moment-length inequalities certify the `.9552` cutoff at the finite algebraic level.

The complete local Y-window estimate, its uniform fine-scale energy bound, and the global reflected-core estimate remain open. Ordinary distribution estimates for the synthetic signed models and the two numerical enumerations from the research notes have paper or computational status. They are outside this supplement's Lean theorem inventory.

## One-sided compensation

On a finite set `s`, write the change of source as

$$\delta(n)=b(n)-a(n),\qquad a(n),b(n)\ge0.$$

Here `a` removes prime-source mass. The nonnegative `b` reduces the original composite loss. Define `A = sum a`, `B = sum b`, and the whole-shell zero-class error

$$E=\sum_{q\in\mathrm{mods}}\left|\sum_{n\in s,\ q\mid n}\delta(n)\right|.$$

If the moduli include 1 and a family of primes, deletion vanishes on their zero classes, and each nonzero compensation point has at least two of these prime divisors, Lean proves

$$2B+|B-A|\le E,\qquad A+B\le E.$$

With disjoint deletion and compensation supports, `A+B` equals the total variation of the change. For a partner weight with absolute value at most `M`, the corresponding weighted change is at most `M E`. An error norm taking a supremum over all physical prefixes or intervals dominates the whole-shell norm defined here.

The arithmetic bridge uses the original `actualSource`, its squarefree and target-unit restrictions, its factor count of at least three, and its factor coordinates strictly above `1/8`. Under the explicit cutoff

$$\frac{\log Q}{\log n}>\frac7{16},$$

every nonzero actual composite-source point has at least two distinct prime factors at most `Q`. The integer condition `n^7 < Q^16` discharges the logarithmic cutoff. In the paper application `Q = floor(N^0.46)`, this cutoff and `Q<n` hold eventually on the fixed interior shell. The Lean terminal takes those finite cutoff conditions explicitly.

`actual_capacity_error_lower` imposes `0 <= a <= primeWeight` and `0 <= b <= compositeCapacity`, where `compositeCapacity` equals `-actualSource` on composites and zero on primes. Thus the compensation support premise is derived from actual capacities. This theorem applies to every natural target satisfying its finite hypotheses. It has no restriction to targets of the form `2p`.

## Signed compensation and payment bookkeeping

The signed tests use a detector `R` that equals 1 on deleted prime points. Lean proves the exact identity

$$\sum_n\delta(n)R(n)=\sum_n b(n)R(n)-A.$$

When `b R` vanishes, a detector-error bound controls the entire removed mass. The paper logarithmic detector concentrates the composite side on high-largest-prime ranks three and four. The finite identity is formalized with the detector and its error as explicit arguments. Its summation-by-parts application and this logarithmic classification are described in [the scope correspondence](SCOPE.md).

The rank-five through rank-seven constraints are solved exactly, including all four residuals. With zero residuals,

$$b_5=\frac{161}{16}A,\quad b_6=-\frac{105}{8}A,\quad b_7=\frac{65}{16}A,\quad J_5=-\frac{175}{16}A.$$

The finite inequality on the high-pair count then requires at least `7 A` of added rank-five loss. The rank counts and their geometric applicability are explicit premises of these finite tests. The detector retargeting theorem also records the additional weighted deletion term incurred when the prime source changes.

## Dyadic energy

For `w(j) = (j+1)(j+2)` and `loss(j) = max(0, g(j+1)-g(j))`, Lean proves

$$\left(\sum_{j<n}\mathrm{loss}(j)\right)^2\le\sum_{j<n}w(j)\mathrm{loss}(j)^2.$$

Combining a coarse lower bound `g(n) >= -a V`, a center identity `g(0)=P-M`, and an energy bound `(b V)^2` yields `P >= M-(a+b)V`. The `.49` energy plus `.01` coarse-error specialization gives the `.5` trial-window criterion. The module also verifies the eight `.9552` moment-length lower bounds and the two finite modulo-three center lemmas. The actual analytic energy inequality is an input to this criterion.

## Module and theorem map

| Module | Main declarations |
| --- | --- |
| [Incidence](lean/RestrictedParity/Incidence.lean) | `incidence_sum`, `one_sided_error_lower`, `mass_sum_le_error`, `variation_eq_mass_sum`, `weighted_change_le` |
| [SourceBridge](lean/RestrictedParity/SourceBridge.lean) | `two_small_coordinates`, `actual_composite_two_short_primes`, `logarithmic_cutoff_of_power`, `actual_source_error_lower`, `actual_capacity_error_lower` |
| [SignedConstraints](lean/RestrictedParity/SignedConstraints.lean) | `frozen_high_obstruction`, `high_three_four_obstruction`, `rank_four_obstruction`, `high_rank_residual_solution`, `rank_five_added_cost`, `detector_retarget` |
| [DyadicEnergy](lean/RestrictedParity/DyadicEnergy.lean) | `total_loss_sq_le_energy`, `lower_of_coarse_and_energy`, `trial_lower_of_energy`, `holder_lengths_lower_slice`, `holder_lengths_upper_slice` |

All declarations use the namespace `GoldbachChowla.RestrictedParity`.

## Reproduce verification

The versions match the baseline, Lean **4.35.0** and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. First build the repository's baseline `lean/` using its documented build command. Then run from this supplement's `lean/` directory

```sh
python verify_restricted.py
```

For an existing byte-identical compiled baseline or an explicit toolchain, use

```sh
python verify_restricted.py --base /path/to/built/lean --lean-bin /path/to/lean --lake-bin /path/to/lake
```

The verifier rebuilds all four owning modules in a fresh directory, checks the imported baseline source closure against the public sources and its native Lake freshness, checks every pinned dependency revision, and inventories all owning declarations including private and generated ones. The declaration audit records full types and permits only `propext`, `Classical.choice` and `Quot.sound`. Imported artifacts and source hashes are checked for changes during verification. A local baseline may contain later research modules, provided every baseline module actually imported by this supplement matches the published source byte for byte.

**Verification passed on 2026-12-06.** The fresh run compiled all four modules and audited **65 owning declarations**, including **57 theorem declarations** when generated auxiliary theorems are counted. The source contains the 34 named mathematical theorems listed above. The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

The [verification report](verification/verification.json) records the result. The [source manifest](verification/source_manifest.json) binds the audited source and verifier bytes. The verifier reuses the checked-in [Type II verification infrastructure](../typeii-defects-20261205/lean/verify_typeii.py).

GPT carried out the mathematical development and Lean implementation in collaboration with the repository author. The verification evidence records the kernel-checked scope separately from the remaining analytic research.
