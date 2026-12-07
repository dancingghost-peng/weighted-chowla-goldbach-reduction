# Finite methods supplement

This Lake package collects three sets of finite Lean results. It requires Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lake manifest pins the transitive dependencies. The package builds independently of the Goldbach project.

| Module | Formal scope |
| --- | --- |
| [FiniteFourier](lean/FiniteMethods/FiniteFourier.lean) and [ReflectedLiouville](lean/FiniteMethods/ReflectedLiouville.lean) | Cyclic Parseval and convolution energy, Liouville reweighting, target-dependent block bounds, and finite exceptional-set counting |
| [ShapeMoments](lean/FiniteMethods/ShapeMoments.lean) | Shape-moment rigidity, parity and weak duality |
| [CertificateCore](lean/FiniteMethods/CertificateCore.lean) and [ShapeCertificates](lean/FiniteMethods/ShapeCertificates.lean) | Exact rational data and elaboration-time certificate replays for total sizes 8, 12, 16 and 20 |
| [CongruenceModel](lean/FiniteMethods/CongruenceModel.lean) | Masked partition coefficients, finite marginal cancellation, arithmetic divisibility and the distinguished-window identity |

The [declaration audit](audit/Axioms.lean) checks the 30 listed public theorem entry points. The shape certificate replays run separately during elaboration. The analytic estimates and asymptotic statements associated with these finite results remain outside this package's scope.

## Build and verify

With Elan, Git and Python 3.10 or later, from this directory run the following commands.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Fourier.ZMod Mathlib.NumberTheory.ArithmeticFunction.Liouville Mathlib.Combinatorics.Enumerative.Partition.Basic Mathlib.Data.Nat.Factors Mathlib.Data.Nat.ModEq Mathlib.Basic.Real.Basic
lake build
python verify.py
```

The verifier checks the Lean version and each dependency commit before rebuilding the seven package modules in a temporary tree. It reads the pinned dependency cache, checks the named axioms, replays the four Lean computations and verifies the same certificate data with the Python standard library. Use `--package-cache` to reuse another build of the same dependencies and `--lean` to choose a Lean executable. Use `--report PATH` to save a JSON record.

## Replay the exact certificate data

```sh
python -S certificates/parity_lp.py --verify-only
python -S certificates/export_lean_data.py --check lean/FiniteMethods/ShapeCertificates.lean
```

The first command checks saved primal and dual vectors using exact rational arithmetic. The second compares the generated Lean lists and replay commands with the checked-in source. Both commands work with site packages disabled. The optional optimizer in `parity_lp.py` uses NumPy, SciPy and, for exact reconstruction of some candidate vectors, SymPy. Use `--output PATH` when generating new data to keep the audited certificate available.
