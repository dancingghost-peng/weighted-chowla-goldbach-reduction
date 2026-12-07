# Complete low-product Type II interface

[OriginalLowProduct.lean](lean/Paper01/OriginalLowProduct.lean) connects the
existing complete-quotient estimate to the literal original Vaughan
rectangles. It also proves that deleting the low-product coefficient changes
the total over the actual dyadic prime family by an arbitrarily small
inverse-logarithmic multiple of the target scale.

[SourceSharpness.lean](lean/Paper01/SourceSharpness.lean) evaluates the literal
integer source at a supplied rank-seven vector satisfying the stated
shell, unit, roughness and geometric conditions.
[Audit.lean](lean/Paper01/Audit.lean) checks the primary types and axiom sets.

The arithmetic inputs are the existing
[Type II bridge](../typeii-defects-20261205/README.md), its Fractional
dependencies, and the rank files under
[remainder closure](../remainder-closure-20261205/lean).
The estimate applies to complete quotients with a product modulus in the
ordinary Bombieri–Vinogradov range. The full high-product contribution and the
existence of the rank-seven input at every target are separate from these Lean
declarations.

Use the main checkout's pinned Lean 4.35.0 and Mathlib. Once that checkout is
built, run from the repository root.

~~~sh
python lean/scripts/verify_research_extensions.py --scope low-product --build-dir /path/to/empty-directory
~~~

The verifier freshly compiles the needed sources and checks the transitive
axiom sets printed by the audit entry. The original historical audit scopes
remain separate.
