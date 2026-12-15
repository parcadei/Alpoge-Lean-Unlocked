import P.ExistsGeometricBoundOfGenerators_M46347
import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem matrix_condition_of_equivariant_contraction (exists_integral_regular_representation : translated_coordinate_eq_neg_trace_term) (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (chart_linear_comp_eq_transition : FieldPointFunctor) (co : local_height_condition) : prime_power_window_absolute_value_bound := by
  intro S k K _ _ _ _ D hD v wed_100 h1 ν n
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := co S k K D hD v wed_100 ν n
  choose ξ hξ using (exists_integral_regular_representation k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := elimination_indices_mem S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := valuation_scale v (derivation_bound_of_polynomial_system D.Q (D.G ν w)) (wt v D.b D.exists_exponential_counting_parameters.ξ w)
  have key (w) (hw : w ∈ homogeneous_elimination_estimate S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → SquareCornerBounds v D.X D.b w (D.G ν w) δ) ∧
      (SquareCornerBounds v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨tez_100, twm_100⟩ := elimination_weight_bounds hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := chart_linear_comp_eq_transition k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.exists_integral_tuple_of_valuation_bound.1.mono twm_100)
      hD.eq_zero_of_grid_vanishing.1 (Dua_100.pow_mul_mem_of_span_mul_le (bas w hw))
    obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := p2 v
    replace projection_eq_of_bracket_eq_zero := projection_eq_of_bracket_eq_zero wed_100 h1
    have pos (j) : 0 < wt v D.b D.exists_exponential_counting_parameters.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (cartan_sum_bracket_generators.exists_complementary_rank_minor k _ _ (derivation_bound_of_polynomial_system D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := cartan_sum_bracket_generators.local_derivation_defect k _ _ v (derivation_bound_of_polynomial_system D.Q (D.G ν w)) (wt v D.b D.exists_exponential_counting_parameters.ξ w) wed_100 fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [projection_eq_of_bracket_eq_zero]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [projection_eq_of_bracket_eq_zero, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ homogeneous_relations_of_aeval_kernel v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (exi_114 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, exists_finite_valuation_neighborhood v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n) ((D.one_le_valuation_of_integral_ratios ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : exi_114 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.one_le_valuation_of_integral_ratios ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (Dua_100.pow_mul_mem_of_span_mul_le (bas 2 m1) i)]; rfl
    have o := (cartan_sum_bracket_generators.absolute_value_valuation_compat k _ _ v _ _ wed_100 c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((curve_point_vanishing_of_fiber_hypotheses _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (curve_point_vanishing_of_fiber_hypotheses η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have shifted_commutator_sandwich_eq_zero := (key _ m1).1
  have mul_106 := (key _ dot_product_singleton_words).1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (key _ ad_cube_apply_eq_ad_apply).1
  have scaled_product_le_scaled_sq := (key _ number_field_polynomial_data_2).1
  have connected_invariant_open_comparison := (key _ core_condition_22).1
  have exists_auxiliary_scale {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, exists_finite_valuation_neighborhood v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n) ((D.one_le_valuation_of_integral_ratios ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [exists_auxiliary_scale shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [exists_auxiliary_scale shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison], by linarith [exists_auxiliary_scale mul_106 shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison], by linarith [exists_auxiliary_scale ad_mul_vec_eq_inclusion_mul_ad_mul_projection mul_106 shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq connected_invariant_open_comparison],
      by linarith [exists_auxiliary_scale scaled_product_le_scaled_sq mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection shifted_commutator_sandwich_eq_zero connected_invariant_open_comparison], by linarith [exists_auxiliary_scale connected_invariant_open_comparison mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq shifted_commutator_sandwich_eq_zero]]
  · rw [OppositeUnipotentFactorization.exists_aeval_compatible_specialization, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.mab_100 _ m1), (key _ dot_product_singleton_words).2.2 (h.mab_100 _ dot_product_singleton_words), (key _ ad_cube_apply_eq_ad_apply).2.2 (h.mab_100 _ ad_cube_apply_eq_ad_apply),
      (key _ number_field_polynomial_data_2).2.2 (h.mab_100 _ number_field_polynomial_data_2), (key _ core_condition_22).2.2 (h.mab_100 _ core_condition_22)]
    simp
  · rw [OppositeUnipotentFactorization.exists_aeval_compatible_specialization, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
