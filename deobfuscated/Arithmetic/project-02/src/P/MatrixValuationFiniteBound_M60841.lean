import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_finite_bound : matrix_valuation_condition_14 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht blo_104 h1 μ hμ
  have sum_109 := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht blo_104 h1
  have hC := T.exists_map_of_projective_relations.has_100
  have hR := T.exists_map_of_projective_relations.valuation_group_data.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.exists_map_of_projective_relations.transcendental_place_condition_3 L Ω F b.1 S M.toResidueValuationFamily (T.exists_map_of_projective_relations.base_witness_eq L Ω t₀ hB b) hM.toCompatibleValuationReductions
  have transfer_invariant_valuation_predicate := T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have symmetric_shear_conjugation : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.discriminant_error_control L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have tendsto_inv_pow_at_top_zero : local_sections_eq_near_of_eq X M k (S.nonproportional_of_distinct_unit_residues β) t ≠ 0 := fun h => by simp [h, Place_1.valuation_eq_exp_neg_order] at h1
  have v1 := (hM.valuation_eq_one_iff_red_ne_zero (hO (S.nonproportional_of_distinct_unit_residues β)).2.1).mpr tendsto_inv_pow_at_top_zero
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have adjoint_relation_of_local_coordinates : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (symmetric_shear_conjugation γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.filtration_data_of_injective_cast, ∀ δ, M.height_estimate_of_quartic_duplication Ω δ (t * M.gen X (S.adj_100 γ) ^ k) = M.height_estimate_of_quartic_duplication Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.translate_arithmetic_action _ _ _ ((map_ne_zero _).mpr c0) (adjoint_relation_of_local_coordinates γ), K.even_height_inequalities_zero _ _ c0, zero_add]
  have lie_102 : ∀ γ, (M.height_estimate_of_quartic_duplication Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.filtration_data_of_injective_cast then M.height_estimate_of_quartic_duplication Ω (S.adj_100 γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.valuation_pow_degree_le_of_total_degree_le (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.fiber_bound_eq_zero_iff hC (adjoint_relation_of_local_coordinates γ) (hO γ).1).mp ((hM.embedding_weight_correction hC hR hm.group γ (adjoint_relation_of_local_coordinates γ)).trans h)
  have h_loc_21736 : (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.nonproportional_of_distinct_unit_residues β).1 (t * M.gen X (S.nonproportional_of_distinct_unit_residues β) ^ k)) = 1 := h1
  have ne : S.adj_100 (S.nonproportional_of_distinct_unit_residues β) ≠ S.adj_100 β := fun h => f2 (S.adjoint_relation_injective_1 h)
  have map_zeta_ratio_inv_action := lie_102 (S.nonproportional_of_distinct_unit_residues β) (by
    rw [if_pos f1, K.eq_dehomogenization_of_homogeneous_iff _ _ 1 (by rwa [one_smul]), one_smul, h_loc_21736, ← sg _ f1, sum_109 _ tt, if_neg ne, if_pos rfl]
    rfl)
  have analytic_at_of_local_condition := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, ratio_multiplier_zero] at analytic_at_of_local_condition
  have mu_ne_zero : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (ratio_multiplier_pos_iff μb).mp (hμ ▸ analytic_at_of_local_condition)
  have quadratic_residual_le_two : M.complex_differentiable_iff_antilinear_zero X k (S.adj_100 β).1 t = b.1 μ := by
    have commuting_span_involution_bound := T.loc.finite_valuation_condition_2 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (commuting_span_involution_bound _ (hO _).1 v1).1
    have a2 := (commuting_span_involution_bound _ (fun x hx => x.inverse_local_contribution hC (adjoint_relation_of_local_coordinates _) (map_zeta_ratio_inv_action x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.red_inv_of_valuation_one v1, Place_1.valuation_exponent_inv_3 _ hC.intermediate_field_polynomial_condition_holds_6 ((hM.valuation_eq_one_iff_red_ne_zero v1.le).mp v1), h_loc_21736, map_inv₀, val_102] at a2
    rw [h_loc_21736] at a1
    have wei_121 : M.v (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)).1 (t * M.gen X (S.nonproportional_of_distinct_unit_residues β) ^ k) ≠ 0 := (map_ne_zero _).mpr (adjoint_relation_of_local_coordinates _)
    rw [← tt, ← (transfer_invariant_valuation_predicate _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((multiplier_le_iff μb wei_121).mp (by linarith)) ((multiplier_le_iff wei_121 μb).mp (by linarith))
  have exists_monic_division_degree_bound : ∀ γ, (∀ x, M.Over x γ → x.valuation_pow_degree_le_of_total_degree_le (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.complex_differentiable_iff_antilinear_zero X k γ.1 t →
      b.1 μ ≤ M.complex_differentiable_iff_antilinear_zero X k (S.adj_100 γ).1 t → ∃ u ∈ M.Pol_101 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (transfer_invariant_valuation_predicate γ k t).1, zpow_natCast] at a2
    rw [← (transfer_invariant_valuation_predicate γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [symmetric_shear_conjugation γ]⟩
    · simpa only [add_zero] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition μ) (x.inverse_local_contribution hC (adjoint_relation_of_local_coordinates γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ eva_108 => ?_, ?_⟩
  · by_cases a2 : γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β)
    · refine exists_monic_division_degree_bound γ (fun x hx => ?_) (by rw [hγ, quadratic_residual_le_two]) ?_
      · rw [a2] at hx ⊢
        rw [← map_zeta_ratio_inv_action x (M.over_transform_iff.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.valuation_neg hC.intermediate_field_polynomial_condition_holds_6]
      · rw [a2, S.pointwise_refl_eq_1, ← (transfer_invariant_valuation_predicate _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.filtration_data_of_injective_cast := fun h => ((lie_bracket_matrix_intertwine γ h).mp hγ).elim eva_108 a2
      refine exists_monic_division_degree_bound γ (lie_102 γ ?_) (by rw [hγ, quadratic_residual_le_two]) (by rw [S.not_mem_iff_fixed.mp nn, hγ, quadratic_residual_le_two])
      rw [if_neg nn, sum_109 γ hγ, if_neg eva_108, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := blo_104
    have mixed_anticommutator_eq_scaled_delta := (co (S.adj_100 β)).2.2.1
    rw [← (transfer_invariant_valuation_predicate β k t).2.1, zpow_natCast] at quadratic_residual_le_two
    have exists_rational_intertwiner_of_weight_vanishing : M.v (S.adj_100 β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((multiplier_le_iff ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have cont_diff_at_smul_fderiv_apply : ∀ a ∈ M.Pol_101 β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.adj_100 β) * h →
        M.v (S.adj_100 β).1 h = b.1 μ ∧ M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.adj_100 β).1 (M.par (S.adj_100 β) * h - t * M.gen X β ^ k) < M.v (S.adj_100 β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.adj_100 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, quadratic_residual_le_two]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt exists_rational_intertwiner_of_weight_vanishing
      have mul_vec_eq_zero_of_det_ne_zero := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, mixed_anticommutator_eq_scaled_delta, one_mul, quadratic_residual_le_two] at mul_vec_eq_zero_of_det_ne_zero
      have determinant_product_equations_of_pos : M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (M.par (S.adj_100 β) * h) = M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (t * M.gen X β ^ k) :=
        hM.order_eq_of_small_difference hC hR (hm.group _) _ s2
      rw [← sg β n1, sum_109 _ rfl, if_pos rfl, K.translate_arithmetic_action _ _ _ (x0 _) fun h' => μb (by rw [← mul_vec_eq_zero_of_det_ne_zero, h', map_zero]),
        K.eq_dehomogenization_of_homogeneous_iff _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at determinant_product_equations_of_pos
      exact ⟨mul_vec_eq_zero_of_det_ne_zero, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (cont_diff_at_smul_fderiv_apply a ha h e).1.le
    have y2 : M.par (S.adj_100 β) ∈ M.ring hC β := by
      have := (hM.par (S.adj_100 β)).1
      rwa [M.atlas_invariant_under_adjoint] at this
    have m1 : a + M.par (S.adj_100 β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.adj_100 β) * a') + M.par (S.adj_100 β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := cont_diff_at_smul_fderiv_apply _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.eq_dehomogenization_of_homogeneous_iff _ _ μ⁻¹ (by rwa [inv_smul_smul₀ mu_ne_zero]), inv_smul_smul₀ mu_ne_zero] at s2
    rw [ResidueValuationFamily.ev, hm.reduction_val_transport (fun c hc => b.modular_multiplier_eq_one hc) hg]
    exact (Place_1.value_ne_zero_iff_order_eq_zero _ hC ((hM.valuation_eq_one_iff_red_ne_zero s1.le).mp s1) (.inr s2.ge)).mpr s2

end w_arith.ValuedFieldExtensions_5.Loc
