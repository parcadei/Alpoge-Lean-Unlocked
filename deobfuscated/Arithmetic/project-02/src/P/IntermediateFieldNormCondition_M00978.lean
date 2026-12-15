import P.TranslatedThresholdFamily_M97857

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem intermediate_field_norm_condition_3 : ultrascale_ball_condition := by
  intro tendsto_coeff_sum_smul sp matrix_reduction_of_auxiliary_bounds ta exists_iterate_stable_prime_subset definable_of_prime_presentations I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine tendsto_coeff_sum_smul.transfer I U K φ κ a hφ halg A _ ((matrix_reduction_of_auxiliary_bounds K A).2 S D.exists_exponential_counting_parameters hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((definable_of_prime_presentations _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := exists_iterate_stable_prime_subset S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((tendsto_coeff_sum_smul.valuation_matrix_of_block_normal_form K L Ω t hB i).1 A _ ((matrix_reduction_of_auxiliary_bounds K A).2 S D.exists_exponential_counting_parameters hmem).1)

end w_arith.ValuedFieldExtensions_5.Data_1
