import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem finite_valuation_condition_23 : relative_place_condition := by
  intro G K hI h_arg_5704 h_loc_23339 hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := sk.2.2.2.1 β n1 v2
  have def_101 := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.adj_100 β).1 = 0 := (hS.2 _ (S.adjoint_mem_iff.mpr n1)).mpr (by rwa [S.pointwise_refl_eq_1])
  have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, deformed_anticommutator⟩ := K.coord L Ω F t hB X b S M hM (S.nonproportional_of_distinct_unit_residues β)
  have x0 : M.v (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)).1 (M.par (S.nonproportional_of_distinct_unit_residues β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : eta_100 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := AbsoluteValueExtensionPoint.exists_continuous_integral_sandwich hB b
    (max_lt ((ratio_multiplier_pos_iff x0).mp (deformed_anticommutator f1).1) ((ratio_multiplier_pos_iff tendsto_inv_pow_at_top_zero).mp (r1 ▸ hη)))
  have valuation_det_le_of_span : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.AdjointInvariantProjector b.1 (S.nonproportional_of_distinct_unit_residues β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.admissible_finite_set {S.nonproportional_of_distinct_unit_residues β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.mem_moved_set_iff_1.mp f1 (Finset.mem_singleton.mp h)⟩
  have mul_idempotent_both := Finset.mem_singleton_self (S.nonproportional_of_distinct_unit_residues β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := h_arg_5704 L Ω F t hB X b S M hM {S.nonproportional_of_distinct_unit_residues β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have shifted_commutator_sandwich_eq_zero : S₁.adj_100 (e.up β) = e.up (S.adj_100 β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => def_101 (Finset.mem_singleton.mp h ▸ e2)
  have mul_106 := (R.cut _ mul_idempotent_both).2
  have m1 := (R.nodes β).mpr n1
  have dot_product_singleton_words := (R.nodes _).mpr (S.adjoint_mem_iff.mpr f1)
  have twm_100 : S₁.val (S₁.adj_100 (e.up β)).1 = 2 := by rw [shifted_commutator_sandwich_eq_zero, e.fst, R.val, v2]
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := (K.skel L S₁).2.2.2.1 _ m1 twm_100
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S₁.nonproportional_of_distinct_unit_residues (e.up β) = S₁.adj_100 (e.up (S.adj_100 (S.nonproportional_of_distinct_unit_residues β))) := by
    rcases (level_subgroup_of_matrix_and_polynomial _ dot_product_singleton_words).mp (by rw [shifted_commutator_sandwich_eq_zero, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.adjoint_relation_injective_1 (e.up.injective (h.trans shifted_commutator_sandwich_eq_zero)))).elim
    · rw [h, S₁.pointwise_refl_eq_1]
  have scaled_product_le_scaled_sq : (S₁.nonproportional_of_distinct_unit_residues (e.up β)).1 ≠ (e.up β).1 := by
    rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_106, e.fst]
    exact ((R.scaled_box_comparison _ mul_idempotent_both).1 _).symm
  have hL : S₁.LowValenceSubset {(S₁.adj_100 (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.mem_moved_set_iff_1.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr twm_100⟩
      rw [shifted_commutator_sandwich_eq_zero, e.fst, e.prime_matrix_condition_of_siegel_geometry]
      exact (hS.1 _).2 d0
    · rcases (level_subgroup_of_matrix_and_polynomial _ (S₁.adjoint_mem_iff.mpr hγ)).mp h with h | h <;> rw [S₁.adjoint_relation_injective_1 h]
      · exact scaled_product_le_scaled_sq
      · rw [lift_compatibility_of_intertwining]
        exact scaled_product_le_scaled_sq.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, projection_eq_of_bracket_eq_zero⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.mem_moved_set_iff_1.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.exists_theta_mem_mul_with_smul_identity _ _ hi'.symm
  have ad_cube_apply_eq_ad_apply : β' ∈ S₂.filtration_data_of_injective_cast := S₂.mem_moved_set_iff_1.mpr fun h => by
    have := p2 β'
    rw [h, hβ', FiniteFieldFamily.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.sum_nat_abs_coeff_le β' = M.value_direct_sum_ge_log_card β - eta_100 (b.1 c) := by
    rw [projection_eq_of_bracket_eq_zero β' ad_cube_apply_eq_ad_apply, hβ', if_pos (Set.mem_singleton _), AnalyticLocalSection.value_direct_sum_ge_log_card, ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 dot_product_singleton_words).2, AnalyticLocalSection.sum_nat_abs_coeff_le, AnalyticLocalSection.sum_nat_abs_coeff_le, shifted_commutator_sandwich_eq_zero, mul_106, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ mul_idempotent_both)).2.2.2 f1, AnalyticLocalSection.value_direct_sum_ge_log_card, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', ad_cube_apply_eq_ad_apply, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (multiplier_le_iff valuation_det_le_of_span tendsto_inv_pow_at_top_zero).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (ratio_multiplier_pos_iff valuation_det_le_of_span).mpr c2
    linarith

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
