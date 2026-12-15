import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem h_arg_12553.exists_rescaled_parameter_bounds {L : Type} [Field L] {S : FiniteFieldFamily L} (E : ∀ i, CartierDivisor L (S.K i)) (δ γ : S.monodromy_comparison_condition) (h : γ.1 = δ.1)
    (eva_108 : γ ≠ δ) (h0 : (E δ.1).finrank_adjoin_le_card_of_galois_labels = 0) (hp : ∀ ε : S.monodromy_comparison_condition, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => eva_108 (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem valuation_linear_independence_2 : extended_family_estimate := by
  intro GradedFractionGenerators K transfer_invariant_valuation_predicate cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := GradedFractionGenerators.has_100
  have hβ : β ∈ S.filtration_data_of_injective_cast := (Finset.mem_filter.1 he).1
  obtain ⟨-, eventually_one_le_weighted_norm_sq, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.monodromy_comparison_condition, M.complex_differentiable_iff_antilinear_zero X n γ.1 q = 1 → (∀ x, M.Over x γ → x.finrank_le_sum_local_contributions 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.adj_100 γ).1 (q * M.gen X γ ^ n) = M.complex_differentiable_iff_antilinear_zero X n (S.adj_100 γ).1 q ∧
      γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q γ.1 * S.gen γ ^ n) = (hol_100 L (M.cusp_norm_bounds X n q γ.1) + n • ((S.X γ.1).K + S.component_divisor γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, triple_sub_one_mul_eq_zero⟩ := transfer_invariant_valuation_predicate L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at h
    have tendsto_inv_pow_at_top_zero : M.cusp_norm_bounds X n q γ.1 ≠ 0 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.filtration_iff_le_valuation q0).1 ((mem_place_ring_iff cl).1 hq x)
    · rw [triple_sub_one_mul_eq_zero h.le, cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (mul_ne_zero tendsto_inv_pow_at_top_zero (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ tendsto_inv_pow_at_top_zero (zpow_ne_zero n (sg γ).1), γ.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 (sg γ).1, (sg γ).2,
        Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation tendsto_inv_pow_at_top_zero]
      rfl
  have analytic_reduction_of_algebraic_bounds : ∀ q ∈ X.R n 0, ∀ γ ∉ S.filtration_data_of_injective_cast, M.complex_differentiable_iff_antilinear_zero X n γ.1 q = 1 →
      0 ≤ (hol_100 L (M.cusp_norm_bounds X n q γ.1) + n • ((S.X γ.1).K + S.component_divisor γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := key q hq γ h
    rw [← connected_invariant_open_comparison, ← scaled_product_le_scaled_sq, ← γ.2.filtration_iff_le_valuation ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero mul_106.le).1 mul_106)]
    exact (hM.value γ _ ⟨shifted_commutator_sandwich_eq_zero, mul_106.le, by rw [S.not_mem_iff_fixed.1 hγ]; exact mul_106.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.filtration_data_of_injective_cast, M.complex_differentiable_iff_antilinear_zero X n γ.1 q = 1 →
      eta_100 (M.complex_differentiable_iff_antilinear_zero X n (S.adj_100 γ).1 q) ≤ γ.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q γ.1 * S.gen γ ^ n) * M.sum_nat_abs_coeff_le γ := fun q hq γ hγ h => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := key q hq γ h
    rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← scaled_product_le_scaled_sq]
    exact (K.finite_valuation_condition_2 L Ω F t ht X b S M hM.pre γ hγ _ shifted_commutator_sandwich_eq_zero mul_106).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at h
  have integral_matrix_cast_eq := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≠ 0 := fun i => (map_ne_zero _).2 (integral_matrix_cast_eq i)
  have main : eta_100 (M.complex_differentiable_iff_antilinear_zero X n (S.nonproportional_of_distinct_unit_residues β).1 q) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) * M.value_direct_sum_ge_log_card β := by
    obtain ⟨c, c0, hc⟩ := hM.exists_smul_valuation_eq_one_1 (S.adj_100 β).1 (integral_matrix_cast_eq _)
    replace hc : M.complex_differentiable_iff_antilinear_zero X n (S.adj_100 β).1 (c • q) = 1 := by rwa [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.adjoint_mem_iff.2 f1
    have g2 := (lie_bracket_matrix_intertwine _ g1).2 (Or.inr rfl)
    have hc' : M.complex_differentiable_iff_antilinear_zero X n (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -, scaled_product_le_scaled_sq, -⟩ := key q hq β h
    obtain ⟨-, exists_square_decomposition_of_quartic, -, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.adj_100 β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.finite_valuation_condition_8 L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ exists_square_decomposition_of_quartic)
    have s2 := M.fiber_bound_nonneg cl (fun z => by simp [z] at mul_106) shifted_commutator_sandwich_eq_zero
    rw [AnalyticLocalSection.lie_102, s1, if_pos hβ, one_smul, ← e, scaled_product_le_scaled_sq, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi] at s2
    have mul_vec_eq_zero_of_det_ne_zero := h_arg_12553.exists_rescaled_parameter_bounds (fun i => hol_100 L (M.cusp_norm_bounds X n (c • q) i) + n • ((S.X i).K + S.component_divisor i)) _ _ g2
      (fun z => f2 (S.adjoint_relation_injective_1 z)) (by
        rw [CartierDivisor.support_partial_degree_add, cl.algebra_condition_12 _ _ (M.cusp_norm_bounds X n _ _) ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero hc.le).1 hc),
          CartierDivisor.integral_relation_over_fraction_field, ← FiniteFieldFamily.d,
          (hB.2 _ (S.adjoint_mem_iff.2 hβ)).2 (by rw [S.pointwise_refl_eq_1]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 spe_100 => by
        simpa only [] using analytic_reduction_of_algebraic_bounds _ hq' ε (fun z => ((lie_bracket_matrix_intertwine ε z).1 e1).elim e2 spe_100) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have curve_point_vanishing_of_fiber_hypotheses := congrArg eta_100 hc
    rw [S.pointwise_refl_eq_1, (ln _ f1).2] at c2
    rw [coordinate_functional_smul hM, val_131 (by simpa using c0) (v0 _)] at c2 curve_point_vanishing_of_fiber_hypotheses
    rw [AnalyticLocalSection.value_direct_sum_ge_log_card]
    linarith [multiplier_one]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := analytic_reduction_of_algebraic_bounds q hq _ hP h
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent (f := M.cusp_norm_bounds X n q _) cl.algebraic_relation ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero h.le).1 h)] at this
    simpa [eventually_one_le_weighted_norm_sq, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X n i q) (Finset.mem_univ (S.nonproportional_of_distinct_unit_residues β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (multiplier_le_iff ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
