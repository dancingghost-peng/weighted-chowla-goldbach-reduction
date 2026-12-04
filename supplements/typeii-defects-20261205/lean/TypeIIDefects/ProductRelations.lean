import Mathlib.Tactic

/-!
# Integer product relations and the CRT affine line

The statements below use whole products, without replacing their prime-factor
labels by smooth or unrestricted variables.  They are algebraic identities.
No distribution, primality, CRT-existence, or asymptotic claim is made here.
-/

namespace GoldbachChowla.TypeIIDefects

theorem product_shifted_target
    (a p b r u c q q' N : ℤ)
    (hprod : u - b * c = p * r)
    (htarget : a * u + p * q = N)
    (hshift : q' = q + a * r) :
    a * b * c + p * q' = N := by
  have hbc : b * c = u - p * r := by linarith [hprod]
  calc
    a * b * c + p * q' = a * (b * c) + p * q' := by ring
    _ = a * (u - p * r) + p * (q + a * r) := by rw [hbc, hshift]
    _ = a * u + p * q := by ring
    _ = N := htarget

theorem product_mixed_target
    (a p b r u c q N : ℤ)
    (hprod : u - b * c = p * r)
    (htarget : a * u + p * q = N) :
    a * b * c + p * q = N - a * p * r := by
  have hbc : b * c = u - p * r := by linarith [hprod]
  calc
    a * b * c + p * q = a * (b * c) + p * q := by ring
    _ = a * (u - p * r) + p * q := by rw [hbc]
    _ = (a * u + p * q) - a * p * r := by ring
    _ = N - a * p * r := by rw [htarget]

/-- The determinant identity needs only the original target and quotient shift. -/
theorem product_determinant
    (a p r u q q' N : ℤ)
    (htarget : a * u + p * q = N)
    (hshift : q' = q + a * r) :
    u * q' - (u - p * r) * q = N * r := by
  rw [hshift]
  calc
    u * (q + a * r) - (u - p * r) * q =
        (a * u + p * q) * r := by ring
    _ = N * r := by rw [htarget]

theorem product_determinant_with_cofactor
    (a p b r u c q q' N : ℤ)
    (hprod : u - b * c = p * r)
    (htarget : a * u + p * q = N)
    (hshift : q' = q + a * r) :
    u * q' - (b * c) * q = N * r := by
  have hbc : b * c = u - p * r := by linarith [hprod]
  rw [hbc]
  exact product_determinant a p r u q q' N htarget hshift

/-- Whole-product coordinate on the integer affine line. -/
def productLineU (u0 p b t : ℤ) : ℤ :=
  u0 + p * b * t

/-- The retained second-source prime candidate. -/
def productLineC (c0 p t : ℤ) : ℤ :=
  c0 + p * t

/-- The first retained partner prime candidate. -/
def productLineQ (q0 a b t : ℤ) : ℤ :=
  q0 - a * b * t

/-- The shifted retained partner prime candidate. -/
def productLineQ' (q0 a b r t : ℤ) : ℤ :=
  productLineQ q0 a b t + a * r

theorem productLine_difference
    (u0 c0 p b r t : ℤ) (hbase : u0 = b * c0 + p * r) :
    productLineU u0 p b t - b * productLineC c0 p t = p * r := by
  unfold productLineU productLineC
  rw [hbase]
  ring

theorem productLine_target
    (u0 q0 a p b t N : ℤ) (hbase : a * u0 + p * q0 = N) :
    a * productLineU u0 p b t + p * productLineQ q0 a b t = N := by
  calc
    a * productLineU u0 p b t + p * productLineQ q0 a b t =
        a * u0 + p * q0 := by
      unfold productLineU productLineQ
      ring
    _ = N := hbase

theorem productLine_shifted_target
    (u0 c0 q0 a p b r t N : ℤ)
    (hprod : u0 = b * c0 + p * r)
    (htarget : a * u0 + p * q0 = N) :
    a * b * productLineC c0 p t + p * productLineQ' q0 a b r t = N := by
  exact product_shifted_target a p b r
    (productLineU u0 p b t) (productLineC c0 p t)
    (productLineQ q0 a b t) (productLineQ' q0 a b r t) N
    (productLine_difference u0 c0 p b r t hprod)
    (productLine_target u0 q0 a p b t N htarget) rfl

theorem productLine_mixed_target
    (u0 c0 q0 a p b r t N : ℤ)
    (hprod : u0 = b * c0 + p * r)
    (htarget : a * u0 + p * q0 = N) :
    a * b * productLineC c0 p t + p * productLineQ q0 a b t =
      N - a * p * r := by
  exact product_mixed_target a p b r
    (productLineU u0 p b t) (productLineC c0 p t)
    (productLineQ q0 a b t) N
    (productLine_difference u0 c0 p b r t hprod)
    (productLine_target u0 q0 a p b t N htarget)

theorem productLine_determinant
    (u0 q0 a p b r t N : ℤ)
    (htarget : a * u0 + p * q0 = N) :
    productLineU u0 p b t * productLineQ' q0 a b r t -
      (productLineU u0 p b t - p * r) * productLineQ q0 a b t = N * r := by
  exact product_determinant a p r (productLineU u0 p b t)
    (productLineQ q0 a b t) (productLineQ' q0 a b r t) N
    (productLine_target u0 q0 a p b t N htarget) rfl

/-- Recover the three exact integer quotients from the affine line. -/
theorem productLine_quotients
    (u0 c0 q0 a p b r t N : ℤ)
    (hprod : u0 = b * c0 + p * r)
    (htarget : a * u0 + p * q0 = N)
    (hp : p ≠ 0) (hb : b ≠ 0) :
    (productLineU u0 p b t - p * r) / b = productLineC c0 p t ∧
    (N - a * productLineU u0 p b t) / p = productLineQ q0 a b t ∧
    (N - a * productLineU u0 p b t + a * p * r) / p =
      productLineQ' q0 a b r t := by
  have hdiff := productLine_difference u0 c0 p b r t hprod
  have hN := productLine_target u0 q0 a p b t N htarget
  constructor
  · apply Int.ediv_eq_of_eq_mul_right hb
    linarith [hdiff]
  constructor
  · apply Int.ediv_eq_of_eq_mul_right hp
    linarith [hN]
  · apply Int.ediv_eq_of_eq_mul_right hp
    calc
      N - a * productLineU u0 p b t + a * p * r =
          p * productLineQ q0 a b t + a * p * r := by linarith [hN]
      _ = p * productLineQ' q0 a b r t := by
        unfold productLineQ'
        ring

/-- Finite-difference determinant of (s,r) ↦ (u0+p*s, u0+p*s-p*r).
It is purely algebraic; no analytic Jacobian or counting assertion is used. -/
theorem product_sr_difference_determinant (u0 p s r : ℤ) :
    ((u0 + p * (s + 1)) - (u0 + p * s)) *
        ((u0 + p * s - p * (r + 1)) - (u0 + p * s - p * r)) -
      ((u0 + p * s) - (u0 + p * s)) *
        ((u0 + p * (s + 1) - p * r) - (u0 + p * s - p * r)) =
      -(p ^ 2) := by
  ring

#print axioms product_shifted_target
#print axioms product_mixed_target
#print axioms product_determinant
#print axioms productLine_shifted_target
#print axioms productLine_determinant
#print axioms productLine_quotients
#print axioms product_sr_difference_determinant

end GoldbachChowla.TypeIIDefects
