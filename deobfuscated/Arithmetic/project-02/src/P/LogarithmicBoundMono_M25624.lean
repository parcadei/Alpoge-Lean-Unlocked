import P.ModelLiftingPrinciples_M49747

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness

private theorem logarithmic_bound_mono {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : laurent_subalgebra_height_bound m A h) (hle : h ≤ h') : laurent_subalgebra_height_bound m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem log_absolute_value_bound : number_field_absolute_value_condition_89 := by
  intro h_exists_155 h_loc_2306 g r ε B hg h_arg_10365 F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨h_arg_11999, h_le_2133⟩ := h_exists_155 F E g A
    ((1 + ε) * (finite_place_set_weight (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine logarithmic_bound_mono (h_loc_2306 E g m (exists_countable_compatible_extension A E) _ hg hm h_arg_11999 (h_le_2133 (h_arg_10365 F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_3154 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_loc_3154]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
