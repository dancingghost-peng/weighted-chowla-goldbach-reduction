# Third-party proof sources

Updated: December 4, 2026.

The ordinary prime-counting Bombieri–Vinogradov proof in
[`lean/ErdosStraus/BombieriVinogradov`](lean/ErdosStraus/BombieriVinogradov/)
is vendored from [sushaan-k/erdos-straus-lean](https://github.com/sushaan-k/erdos-straus-lean),
commit `f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660`.
The upstream sources also identify their derivation from
[subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean),
commit `9d4c3a4`, Copyright 2026 UyNewNas.

The original source headers and the
[Apache License 2.0](lean/third_party/BombieriVinogradov/LICENSE) are retained.
Eight source files contain proof-script or import adaptations for Lean 4.35
and its pinned Mathlib version; their mathematical definitions and theorem
statements are preserved. The
[compatibility patch](lean/third_party/BombieriVinogradov/BV_COMPATIBILITY.patch)
and [provenance record](lean/third_party/BombieriVinogradov/PROVENANCE.json)
describe these edits.

The [frozen manifest](lean/third_party/BombieriVinogradov/FROZEN_SOURCE_MANIFEST.json)
binds the copied sources to their upstream and adapted hashes.
The [independent build record](lean/third_party/BombieriVinogradov/BUILD_VERIFICATION.json)
and [terminal output](lean/third_party/BombieriVinogradov/terminal.log)
record the successful 41-module compatibility check and the terminal
theorem's three standard foundational axioms. This independent check does
not establish estimates for the explicit weighted source by itself. Historical integration flags describe that independent check's original snapshot. The current actual-source integration is documented in the [full manuscript alignment](lean/docs/FULL_MANUSCRIPT_ALIGNMENT.md) and [baseline declaration audit](lean/audit/audit_result.json).

The elementary prime Mertens proofs and the parameter-free reciprocal-prime
window proof in four modules, from
[`PrimeHarmonicArithmetic`](lean/GoldbachChowla/Analytic/PrimeHarmonicArithmetic.lean)
through [`PrimeHarmonicWindow`](lean/GoldbachChowla/Analytic/PrimeHarmonicWindow.lean),
are adapted from the same upstream project's local source archive.
The selected upstream content hashes, proof scope, and changes
needed for the pinned Mathlib are recorded in
[`PrimeMertens/PROVENANCE.json`](lean/third_party/PrimeMertens/PROVENANCE.json).
No unverified upstream commit is asserted for that archive.
Its [Apache License 2.0](lean/third_party/PrimeMertens/LICENSE) is retained.
The [baseline declaration audit](lean/audit/audit_result.json) includes
these modules under Lean 4.35. The frozen Bombieri–Vinogradov
vendor sources were not modified for this adaptation.

## Fractional marking: integer interval residue counts

The supplement retains Jeremy Tan's 2024 Mathlib source
[`IntervalMod.lean`](supplements/fractional-marking-20261204/lean/Fractional/IntervalMod.lean)
byte for byte from `Mathlib/Data/Int/CardIntervalMod.lean`, at Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
Its [provenance record](supplements/fractional-marking-20261204/lean/Fractional/IntervalMod.provenance.json)
includes the upstream URL and source hash. The original copyright header and
the full [Apache License 2.0](supplements/fractional-marking-20261204/lean/Fractional/IntervalMod.mathlib-LICENSE)
are retained. This unchanged upstream source is compiled under a separate
module path to reuse the pinned library without modifying its cached files.
