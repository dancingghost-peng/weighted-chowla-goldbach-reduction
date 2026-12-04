import GoldbachChowla.Weight.SignFive
import GoldbachChowla.Weight.SignSix
import GoldbachChowla.Weight.SignSeven

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

/-- The full pointwise sign theorem for the actual rough coagulation domain. -/
theorem weight_sign {U : List ℝ} (hU : WeightH U) : indexSubsetSum U ≤ 0 := by
  by_cases hlen : 8 ≤ U.length
  · rw [indexSubsetSum_eq_zero_of_length_ge_eight hU hlen]
  rcases U with _ | ⟨a, U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨b, U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨c, U⟩
  · exact le_of_eq (indexSubsetSum_two_eq_zero hU)
  rcases U with _ | ⟨d, U⟩
  · exact indexSubsetSum_three_nonpos hU
  rcases U with _ | ⟨e, U⟩
  · exact indexSubsetSum_four_nonpos hU
  rcases U with _ | ⟨f, U⟩
  · exact indexSubsetSum_five_nonpos hU
  rcases U with _ | ⟨g, U⟩
  · exact indexSubsetSum_six_nonpos hU
  rcases U with _ | ⟨h, U⟩
  · exact indexSubsetSum_seven_nonpos hU
  simp only [List.length_cons] at hlen
  omega

end GoldbachChowla

