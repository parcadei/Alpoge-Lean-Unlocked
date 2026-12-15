import P.ModelLiftingPrinciples_M66940

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData

private theorem log_height_condition_mono {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : character_family_height_bound m χ h) (hle : h ≤ h') : character_family_height_bound m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem number_field_absolute_value_bound_11 : arithmetic_absolute_value_condition := by
  intro h_exists_155 h_arg_3709 g n r ε B hg h_arg_10365 F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨h_arg_11999, χ', h_loc_19963, h_le_2133⟩ := h_exists_155 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', h_loc_19963, fun m hm => ?_⟩
  refine log_height_condition_mono (h_arg_3709 E g n m (exists_countable_compatible_extension A E) χ' _ hg hm h_arg_11999 (h_le_2133 _ (h_arg_10365 F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_3154 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_loc_3154]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
