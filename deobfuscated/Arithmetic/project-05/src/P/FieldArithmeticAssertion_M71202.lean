module
public import P.ExistsNonzeroIntegerSpecialization_M96274

@[expose] public section

namespace Corollaries_1

open ProjectiveLineMap

theorem field_arithmetic_assertion : prime_height_condition := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [AbcStatement_1.ht, pair_height, hypersurface_of_finite_trdeg, Height.logHeight₁_div_eq_logHeight, hx]

end Corollaries_1
