import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem generator_index : finite_log_condition_2 := by
  intro tendsto_coeff_sum_smul sp en matrix_reduction_of_auxiliary_bounds exists_uniform_exponent_for_matrix_coefficients K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (exists_filtered_section_pair sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en base_field K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (tendsto_coeff_sum_smul.trop base_field ⊤).neg _ ((tendsto_coeff_sum_smul.trop base_field ⊤).log _
    (tendsto_coeff_sum_smul.mat base_field (Fin M) ⊤ _ (fun τ => (derivation_bound_of_polynomial_system Q f).map τ.φ) _ (fun i j => (tendsto_coeff_sum_smul.alg base_field ⊤).atom _ trivial)
      ((matrix_reduction_of_auxiliary_bounds base_field ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (tendsto_coeff_sum_smul.totals Unit (pure ()) base_field (fun _ => RingHom.id base_field) Empty Empty.elim
    (EventuallyFieldHom.eventually_field_hom_of_ring_hom _ (B := fun _ => base_field) fun _ => RingHom.id base_field)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, power_series_lift_of_generators (RingHom.id base_field) S - power_series_lift_of_generators (RingHom.id base_field) T, hf, fun E _ _ _ T' int_109 => ?_⟩
  simp only [exists_uniform_exponent_for_matrix_coefficients base_field K X s b hb L 1 M Q g f one_pos hL hQ (Dua_100.pow_mul_mem_of_span_mul_le hf)]
  exact h1 E T' int_109

end w_arith.ValuedFieldExtensions_5.Data_1
