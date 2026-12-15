import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

namespace model_height_condition_mono

private theorem log_bound_add_nonneg (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ B) : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F + B := by
  have h1 := w_arith.translated_modular_norm.one_le_number_field_log_bound_1 F
  have h2 : 0 ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x := by
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end model_height_condition_mono

theorem number_field_existence : model_height_condition_mono := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (model_height_condition_mono.log_bound_add_nonneg F (G.coeff 0) B (hB 0))) hh

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
