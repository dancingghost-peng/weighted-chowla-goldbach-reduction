# Full manuscript scope alignment

This report maps logical statement and equation labels to the Lean sources included in this repository. It is self-contained as a formalization scope guide; no unpublished manuscript file is required to resolve its file references.

Reviewed on 2026-12-04 against the saved source in this repository. This document records a semantic review of the manuscript and Lean statement boundaries. Build, source freshness and complete declaration-axiom results are separate evidence under ../audit/. Successful compilation alone does not establish translation fidelity.

## Current scope and quantifiers

The manuscript uses one fixed Shell: J_N=(alpha*N,beta*N], with 0<alpha<beta<1 and beta<=2*alpha. Real shell length is (beta-alpha)*N. Basic/Shell.lean uses precisely these strict-left/closed-right endpoints. All shell constants, the integer wheel exponent wheelPow>2, and the integer cutoff exponent are fixed before N tends to infinity through even naturals.

Both terminal declarations in Assembly/WeightedReflectionReduction.lean have the order

    (s : Shell) ->
      exists c0 : Nat,
      forall p : FixedParameters, c0 <= p.cutoffPow ->
      [eventual-even core budget for this same p] ->
      [eventual-even prime-pair lower bound, positivity and Represents N].

No caller supplies ordinary BV, an arithmetic mass bound, a density integral bound, a tail estimate, or a ledger error in these terminals. The existence of c0 is established before the budget is assumed. The two terminal branches preserve the same parameter object in the budget and conclusion:

| Core assumption | Terminal | Output |
| --- | --- | --- |
| actualCore s p N <= actualBudget s p N / 30 eventually even | goldbach_mass_of_one_thirtieth_weighted_reflection_budget | primePairMass >= mainScale/5, positive mass, Represents N |
| actualCore s p N <= actualBudget s p N / 5 eventually even | goldbach_of_one_fifth_weighted_reflection_budget | primePairMass >= mainScale/30, positive mass, Represents N |

The complete reflected budget is an open hypothesis. The project establishes conditional Goldbach reductions.

## Section and statement coverage

The map covers the introduction, weight certificate, actual source, ordinary analysis, wheel normalization, conditional closure, verification discussion, certificate appendix and bibliography. All formal file references below point to included Lean sources.

| Manuscript section label | Scope reviewed | Lean implementation |
| --- | --- | --- |
| sec:introduction | Shell, singular series, ordered logarithmic prime-pair mass, complete reflected rows/center, conditional main theorem | Basic/Shell.lean, Basic/Parameters.lean, Reflection/Definitions.lean, Assembly/WeightedReflectionReduction.lean |
| sec:weight-certificate | Atom/coagulation domain, indexed-subset weight, actual integral density, certificate | Weight/Geometry.lean, Weight/DomainEquivalence.lean, Weight/ExplicitWeight.lean, Weight/FullSign.lean, Weight/Density.lean, Certificate/DensityComplete.lean |
| sec:actual-source | Actual Mobius integer source, rough/small split, square correction, unit projection | Source/IntegerWeight.lean, Source/SmallFactorCancellation.lean, Source/SquareCorrectionAsymptotics.lean |
| sec:ordinary-analysis | Actual-prefix BV, finite common coefficients, direct arithmetic mass lower bound, discrete triangular tail | Analytic/ActualSourcePrefixBV.lean, Analytic/CommonCoefficientUniform.lean, Analytic/SourceCertifiedGlobalMass.lean, Analytic/ActualTailFromBV.lean |
| sec:wheel-normalization | Actual nonnegative wheel budget and eventual one-sided upper normalization | Basic/Parameters.lean, Analytic/WheelBVNormalization.lean |
| sec:conditional-closure | Exact reflection, certified ledger, both fixed budget branches and stronger hypotheses | Reflection/FiniteSplit.lean, Assembly/ReflectionFormula.lean, Assembly/CertifiedMassLedger.lean, Assembly/ActualBVReduction.lean, Assembly/WeightedReflectionReduction.lean |
| sec:verification | Final interfaces and interpretation of evidence | This document and the separately recorded release audit |
| app:weight-certificate | Projection cells, integer charges, refinement and all five integral bounds | Certificate/IntegerChecker.lean, Certificate/CellGeometryFloor.lean, Certificate/CellCapsCharge.lean, Certificate/CellPartitionRefined.lean, Certificate/GridThreeCertified.lean, Certificate/GridFourCertified.lean, Certificate/DensityFiveCertified.lean, Certificate/CellPartitionRows.lean |
| bibliography | Literature and contextual comparisons | Human bibliographic text; no claims of formal verification of citations |

All Lean paths in these tables are relative to lean/GoldbachChowla/ unless stated otherwise.

## Every numbered result

| Manuscript label | Formal correspondence | Alignment assessment |
| --- | --- | --- |
| thm:main | goldbach_mass_of_one_thirtieth_weighted_reflection_budget in Assembly/WeightedReflectionReduction.lean | Exact final /30 budget and /5 mass, single Shell, fixed parameters, eventual-even quantifiers |
| lem:weight-sign | weight_sign in Weight/FullSign.lean; indexSubsetSum_eq_zero_of_small_coordinate in Weight/Sign.lean; explicitWeight definitions and permutation/bound lemmas | Pointwise sign includes equality at 1/8. Finite affine domain and weight-level results in Analytic/WeightFiniteAffine.lean and Analytic/DensityDomainFiniteAffine.lean support the finite-piece assertion |
| prop:weight-certificate | actual_density_lower and actualDensity_mem_unitInterval in Certificate/DensityComplete.lean; certifiedDensity_margin in Reflection/ScalarClosure.lean | Actual coordinate-projection density, no additional numerical integral assumption; conservative c*=0.23407962495704, upper bound 1 |
| lem:source-sign | integerWeight_prime in Source/IntegerWeight.lean; integerWeight_nonpos_on_sourceRegion, actualSource_minorant, actualSource_nonzero_rough, actualSource_nonzero_squarefree, actualSource_nonzero_factor_count, actualSource_integerWeight_abs_le_uniform, actualSource_abs_le_uniform_log_target in Source/SmallFactorCancellation.lean | Actual signed source, including shell, square correction and target-unit mask. Coarse factor-count bound 16 is retained; later BV improves nonzero composites to 3--7 factors |
| lem:coefficients | commonCoefficientUniform_log_precision in Analytic/CommonCoefficientUniform.lean | Fixed arbitrary B0, natural B=ceil(log(N)^B0), natural y in [N^(1/3),N], every fixed real precision; proof uses finite gcd partition |
| lem:ordinary-bv | actualUnitSamplePrefixBV_unconditional and actualFullPrefixBV_unconditional in Analytic/ActualSourcePrefixBV.lean | Literal finite prefix maximum, actual unit-sample or full source prefix center, original target-coprime moduli, every fixed logarithmic precision. Integer A statements cover real A by increasing the requested integer precision |
| lem:certified-mass | actualCertifiedMassLower_unconditional in Analytic/SourceCertifiedGlobalMass.lean; ActualCertifiedMassLower in Assembly/CertifiedMassLedger.lean | Every epsilon>0, eventually even; only a one-sided arithmetic source-mass lower bound with certifiedDensity. Does not identify the mean with actualDensity |
| lem:ordinary-tail | actualSource_largeTail_log_precision_of_fullPrefixBV in Analytic/ActualTailFromBV.lean instantiated with actualFullPrefixBV_unconditional; actual_centerCoefficient_log_precision in Analytic/GYActualCenter.lean | Main term is singularSeries*plainMass of the actual source. For each requested precision there is a cutoff threshold; fixed cutoff chosen before N. Triangular equality retained |
| lem:wheel-normalization | eventuallyEven_wheelBudget_normalization_upper in Analytic/WheelBVNormalization.lean; wheelBudget_nonneg in Basic/Parameters.lean | Exactly the upper allowance (1+1/10000)*mainScale and nonnegativity used by the terminal proof. No two-sided asymptotic rate is asserted as this lemma |
| cor:existence-budget | goldbach_of_one_fifth_weighted_reflection_budget in Assembly/WeightedReflectionReduction.lean | Concrete /5 budget with /30 mass conclusion; no quantification over all ratios below c* |
| cor:stronger-budgets | actual_absolute_budget_implies_upper and actual_strict_budget_implies_upper in Assembly/ActualObjects.lean, followed by the final /30 terminal | Absolute bound or fixed positive margin implies the identical complete upper budget. Existing older reduction interfaces are not used as a substitute for the final ordinary-input discharge |

## Definitions and displayed identities

The following entries cover every non-section label in the manuscript in addition to the named results above.

| Label | Correspondence and convention |
| --- | --- |
| eq:singular-series | singularSeries in Basic/Parameters.lean is the actual convergent odd-prime product times the finite prime-divisor correction. Positivity is proved in Analytic/SingularSeriesPositive.lean |
| eq:prime-pair-mass | primePairMass in Reflection/Definitions.lean; primePairMass_as_sum in Reflection/FiniteSplit.lean counts ordered pairs whose first prime is in the fixed Shell |
| eq:complete-core | center, hit, row, signedRows, unitModuli, completeCore in Reflection/Definitions.lean; actualCore in Assembly/ActualObjects.lean. The center contains mu(N-n); all k<K coprime to N are retained |
| hyp:core | ActualCoreBudget in Assembly/ActualObjects.lean. This is an explicit premise, not an axiom introduced by the project |
| eq:main-conclusion | Final /30 terminal gives all three components: mass lower bound, strict positivity, existential prime representation |
| eq:parameters | weightGamma, weightTheta, weightNu in Weight/Geometry.lean; fixed exact rationals 11/24, 7/16, 1/16 |
| eq:weight-domain | originalG1_iff_weightG1 in Weight/DomainEquivalence.lean; original supremum domain is proved equivalent to the low-total domain |
| eq:explicit-weight | weightBase, weightRaw and explicitWeight in Weight/ExplicitWeight.lean; index subsets count occurrences, even when coordinates coincide |
| eq:weight-density | projectionVector, actualDensityDomain, actualLossIntegrand, actualDensityLoss, actualDensity in Weight/Density.lean; actual_density_integrable in Weight/PolyhedralDomainMeasurable.lean. Lean uses r=k-1 independent coordinates and zero extension outside the actual domain |
| eq:weight-certificate | actual_density_lower and actualDensity_mem_unitInterval; exact conservative constant certifiedDensity |
| eq:integer-weight | smallPart, roughPart, integerDivisorWeight, integerWeight in Source/IntegerWeight.lean. Threshold uses p^16<n, with equality on the rough side; cutoff uses d^24<=n^11. small_threshold_iff_log and divisor_cutoff_iff_log establish the logarithmic forms |
| eq:actual-source | exceptionalComposite, largeSquareCorrection, sourceRegion, actualSource in Source/IntegerWeight.lean. Multiplicities retained by primeFactorsList; n<=1 gives zero; fixed source retains its target-unit projection |
| eq:BV | Classical prime-counting maximal-prefix distribution imported from the vendored ErdosStraus development and transferred through Analytic/ClassicalPrimeDistribution.lean. Prefixes are natural numbers; the center for y>=2 is the shifted logIntegral y=2/log(2)+integral from 2 to y of 1/log(t). Any fixed bounded convention at y=0,1 changes the modulus sum by only O(sum 1/phi(q)), absorbed at every fixed precision. No singular integral through 1 is asserted |
| eq:GY | gyUniform_nat_log_precision in Analytic/GYUniform.lean. Fixed rho and precision, even target, actual coprime Mobius/totient sums, natural cutoff in logarithmic weight |
| eq:coefficient-values | commonCoefficientUniform_log_precision in Analytic/CommonCoefficientUniform.lean; commonWeightedPartial_gcd_formula and commonPartialLog_gcd_gy in Analytic/CommonCoefficientGcdFormula.lean; finite error bounds in Analytic/CommonCoefficientError.lean |
| eq:ordinary-error | fullSourcePrefixMaxError in Analytic/FullSourcePrefixEnvelope.lean and the prefix machinery imported by Analytic/ActualTailFromBV.lean. Prefixes are finite/natural; the equivalent real maximum is constant between successive integers |
| eq:ordinary-bv | ActualFullPrefixBV and its unconditional actual-source theorem; max over y occurs before modulus summation |
| eq:certified-arithmetic-mass | ActualCertifiedMassLower and actualCertifiedMassLower_unconditional; plainMass is in Analytic/DiscreteTailMain.lean and has no reflected Mobius factor |
| eq:ordinary-tail-value | largeTail in Reflection/Definitions.lean and the actual large-tail theorem instantiated with proved actual full-prefix BV |
| eq:center-coefficient | actual_centerCoefficient_log_precision; k<K is strict and includes k=1 (whose logarithmic weight is zero) |
| eq:tail-triangle | Exact complementary-divisor reindexing in Analytic/TriangularTail.lean; retained moduli and square truncation continue to use K*d<=N-n |
| eq:tail-discrete-main | discreteTailMain_eq_partial_sums in Analytic/DiscreteTailMain.lean. All integer quotients are floors; log((N-n)/d) is the real quotient logarithm |
| eq:wheel-normalization | eventuallyEven_wheelBudget_normalization_upper and budget nonnegativity. The proof uses primeShellProfile with exact floor(alpha*N), floor(beta*N) endpoints; its difference from the real J integral is O_J(1/log N), absorbed after the wheel factor at every fixed logarithmic precision |
| eq:prime-detector | prime_detector in Basic/Arithmetic.lean; genuine ArithmeticFunction.moebius, positive integer prime detector |
| eq:raw-rows | rawSmall and centerCoefficient in Reflection/Definitions.lean; centered decomposition in unitRows_centered |
| eq:raw-core | completeCore_raw in Reflection/FiniteSplit.lean |
| eq:affine-reflection | rawSmall_reflection in Reflection/FiniteSplit.lean; actualReflectionSum_eq_rawSmall and actualCore_eq_reflectionSum in Assembly/ReflectionFormula.lean preserve the actual source and gcd mask |
| eq:actual-ledger | actual_certified_finite_ledger and actual_certified_ledger_lower_of_mass_and_BV in Assembly/CertifiedMassLedger.lean. The error is defined around certifiedDensity, not actualDensity; ordinary BV and mass are instantiated in Assembly/ActualBVReduction.lean and Assembly/WeightedReflectionReduction.lean |
| eq:strict-margin | recorded_strict_margin and recorded_budget_margin in Certificate/RecordedArithmetic.lean; certifiedDensity_margin in Reflection/ScalarClosure.lean |
| eq:certificate-enumeration | enumerateParents/gridBranchRange in Certificate/IntegerChecker.lean; coverage and null-section results in Certificate/EnumerationCoverage.lean, Certificate/EnumerationNull.lean and Certificate/EnumerationAE.lean |
| eq:certificate-box | bounds computation in Certificate/IntegerChecker.lean; floorPrefix_encloses_actual_projection in Certificate/CellGeometryFloor.lean |
| eq:certificate-discard | Certificate/CellGeometryFloor.lean floorPrefix_not_rejected_on_domain and rejection soundness; discarded boxes carry no actual-domain loss |
| eq:certificate-charge | Certificate/IntegerChecker.lean and Certificate/CellCapsCharge.lean; actualLossIntegrand_le_active_cellCharge. Counted terms have one-sided directions appropriate to nonnegative loss |
| eq:certificate-cell-integral | Pointwise charge and projection-cube volume bounds in Certificate/CellPartitionRefined.lean and its imported cell-integral machinery |
| eq:certificate-integer-charge | scale=10^14 and outward integer ceiling in Certificate/IntegerChecker.lean; capped_ratio_le_rounded_charge in Certificate/CellCapsCharge.lean |
| eq:certificate-parent-child | integral_actualLoss_parent_le_childrenCharge and integral_actualLoss_cell_le_refinedCharge in Certificate/CellPartitionRefined.lean; parent/children choice is before the arithmetic target, not a pointwise minimum of unrelated heights |

The current manuscript has no continuous source-profile equation, exponential GY equation, general-ratio budget theorem, finite-union shell assertion, or continuous tail-integral equation.

## Certificate details and the arithmetic connection

The appendix now selects all enumerated parents, as the actual Lean selectedThreeAll, selectedFourAll, selectedFiveAll, selectedSixAll and selectedSevenAll definitions do. It no longer claims that the checked development uses an external "largest 512" selection rule.

| Factors k | Projection dimension r | Mesh | Kernel-certified upper charge | Conservative charge used in c* | Formal endpoint |
| --- | --- | --- | --- | --- | --- |
| 3 | 2 | 4096 | 69104914996301 | 69172732674553 | actualDensityLoss_two_le_gridThree / actualDensityLoss_two_le_recorded |
| 4 | 3 | 1024 | 6993977084805 | 7158299051598 | actualDensityLoss_three_le_gridFour / actualDensityLoss_three_le_recorded |
| 5 | 4 | 256 | 235731065574 | 245755179053 | actualDensityLoss_four_le_gridFive / actualDensityLoss_four_le_recorded |
| 6 | 5 | 128 | 13763939729 | 13763939729 | actualDensityLoss_five_le_recorded |
| 7 | 6 | 128 | 1486659363 | 1486659363 | actualDensityLoss_six_le_recorded |
| Total | | | 76349873745772 | 76592037504296 | actual_density_lower and sourceCertificate_checkedTotal_sum |

Every charge is divided by 10^14. The first two sharp entries are certified upper bounds; equality with any external enumerator is not claimed. The old recorded totals remain valid conservative integral bounds via explicit transitivity theorems. The actual enlarged containing sets are used only to cover the actual coagulation domain; the stated integral theorem concerns the actual domain.

For actual arithmetic loss, Certificate/StrictSortedFloorCoverage.lean supplies pointwise coverage of canonical strictly sorted prime tuples, rather than only almost-everywhere coverage. Certificate/SelectedArithmeticLeaves.lean chooses parent or all children by the actual integer comparison and proves both coverage and exact total charge. Analytic/SourcePrimeCellPadding.lean transfers the actual log(n) coordinates in one direction and removes padding. Analytic/SourceCertificateMassAssembly.lean and Analytic/SourceCertifiedGlobalMass.lean then establish the global arithmetic mass without a factorial loss or an assumed integral-density mean.

The source total mass S_F=plainMass and the reflected center M_F=center are different finite sums throughout the revised manuscript.

## Changes made to remove previous scope mismatches

1. **Shell range:** Replaced the prior family allowing finite disjoint unions by one fixed proportional dyadic interior Shell, including literal endpoints. Finite-union linearity is not proved here.
2. **GY rates:** Replaced exp(-c*sqrt(log N)) claims with every fixed inverse-logarithmic precision, matching Analytic/GYUniform.lean. Exponential-rate conversion helpers do not establish an exponential estimate.
3. **Common coefficients:** Replaced the extra infinite Euler convolution with the actual finite gcd/cofactor argument and its quantified error transfer.
4. **BV center:** Replaced the old center c_g*|J intersect [0,y]| by the actual full prefix S_F(y), with the separately proved unit-center equivalence. Deleted the former eq:actual-profile.
5. **Tail:** Replaced the c_g*singularSeries*|J| asymptotic and continuous tail integral by singularSeries*plainMass and the exact discrete triangular main term. Equality at K*d=N-n is retained.
6. **Mass and ledger:** Added the direct certified arithmetic lower bound. The final ledger is one-sided around c*, with the same 1/10000 allowance used by the terminal proof.
7. **Wheel:** Replaced the stronger two-sided local/normalization rate with the internally proved eventual upper normalization needed by the reductions.
8. **Budgets:** Replaced the all-b<c* corollary by the proved concrete /5 budget with /30 output. The /30 main budget and /5 output are preserved.
9. **Certificate:** Replaced a historical 512-largest-parent rule and missing external script paths by the actual all-parent Lean selections, sharper certified upper charges and explicit conservative comparison. Removed unverified equality claims about external enumeration.
10. **Verification text:** Replaced the outdated assertion that final ordinary inputs remain to be connected. The final theorem interfaces now explicitly show their discharge; whole-project build and axiom evidence remains a separate audit.

## Interpretation boundary

This review aligns the manuscript's stated mathematical range with named Lean definitions and proved interfaces. It does not formalize bibliographic history, prose explanations, or a general natural-language-to-Lean parser. Standard analytic proof exposition is a human-readable explanation of the actual chain. The whole-project audit must independently check the saved source and dependency freshness before any claim of a successful release build.
