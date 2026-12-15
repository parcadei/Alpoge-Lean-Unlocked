import P.PrimePowerConditionOfResidueConditions_M39488

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.prime_weighted_distance_estimate
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem exists_iterate_stable_prime_subset {L : Type} [CompleteValuedLattice L] (v : Place_1 L) (x0 x1 z : Mri_100 L) (m : ℝ≥0) (X c : ℝ)
    (h_loc_24386 : isi_100 x0.exists_maximal_ideal_of_valuation = X) (hX1 : isi_100 x1.exists_maximal_ideal_of_valuation = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.exists_fixed_tripotent_of_idempotent (m • z))) :
    dist (v.exists_fixed_tripotent_of_idempotent (m • x0)) (v.exists_fixed_tripotent_of_idempotent (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have first_variable_not_mem_ideal : 0 ≤ X := h_loc_24386 ▸ matrix_norm_nonneg _
  have m0 : (0 : ℝ) ≤ m := m.2
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent (m • x0)) (v.exists_fixed_tripotent_of_idempotent (m • z)) ≤ 2 * m := by
    refine (v.filtration_projection_properties _ _).1.trans ?_
    rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul]
    have h : dist x0.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ 2 := (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.exists_fixed_tripotent_of_idempotent (m • x0)) ProjectiveKobayashiChain.o = m * X := by
    rw [v.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, h_loc_24386]
  have ho : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) ProjectiveKobayashiChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x0)) ProjectiveKobayashiChain.o,
        dist_comm (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x0))]
  have hvol := (v.filtration_projection_properties (m • z) (m • z)).2.1
  have modular_matrix_entry := (v.pairing_le_and_dist_sq_le (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.exists_fixed_tripotent_of_idempotent (m • z)) = m * v.b x1 (v.exists_fixed_tripotent_of_idempotent (m • z)) := by
    have h := v.bound_smul m 0 x1 (v.exists_fixed_tripotent_of_idempotent (m • z))
    rwa [Mri_100.scalar_action_zero] at h
  rw [bs, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, hX1] at modular_matrix_entry
  have d0 := dist_nonneg (x := v.exists_fixed_tripotent_of_idempotent (m • z)) (y := ProjectiveKobayashiChain.o)
  have sq : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) ProjectiveKobayashiChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.exists_fixed_tripotent_of_idempotent (m • x0)) (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x1))]

theorem residue_condition_of_interpolation (residue_pair_value_1 : prime_reduction_condition_1) (filtered_interpolant : modular_congruence_condition) (h_arg_700 : local_test_eq_of_affine_relations) : prime_weighted_distance_estimate := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have local_condition_of_mem_1 : F.AffineRelationSystem (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_loc_8574 := residue_pair_value_1 F (0, 1) local_condition_of_mem_1
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.submodule_le_of_prime_scale F.E (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using h_loc_8574)
  have h_loc_4634 : F.E.arithmetic_compatibility_of_three_comparisons = k * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.scaled_pair_sum]; exact d.degree_invariant_of_weight_parity _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_4634, F.bounded_weight_decomposition,
        ApproximateRootTranslations.norm_sum_le_homogeneous_card]
    push_cast
    ring
  dsimp only
  have h_loc_8517 : F.AffineRelationSystem ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_loc_4530 := residue_pair_value_1 F ((u : ℤ), 1) h_loc_8517
  obtain ⟨exists_uniform_representation_parameters, polynomial_ideal_complexity_bound, -, -⟩ := filtered_interpolant F S (0, 1) hy local_condition_of_mem_1
  obtain ⟨z, finite_of_separating_valuations, -, derivation_eq_on_transcendence_basis, polynomial_index_of_pair⟩ := RealScaleEstimates.exists_nonzero_smul_of_common_image d exists_uniform_representation_parameters ((k : ℝ≥0)⁻¹)
  have h_loc_15687 : weighted_atlas_transform.is_bounded_integral_filtration z (ρ + 1) := by
    have h := polynomial_index_of_pair _ polynomial_ideal_complexity_bound
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using h_loc_4530) finite_of_separating_valuations h_loc_15687
  have matrix_reduction_of_auxiliary_bounds := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.mass F.E.toData_1 hk 1 (by simp) (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using h_loc_8574) k (by simp)
      (by positivity) z (ρ + 1) h_loc_15687
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at matrix_reduction_of_auxiliary_bounds
  have short := Mri_100.dist_normalize_le_of_zero (A.pl ℓ).pairing_singleton_eq_integral z ((k : ℝ≥0)⁻¹ • F.E.exi_113 (0, 1))
  rw [Mri_100.filtration_value_smul] at short
  have e0 : F.exi_113 (0, 1) = F.E.exi_113 (0, 1) := by
    simp only [ApproximateRootTranslations.exi_113, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_zero, Int.cast_one]
  have e1 : F.exi_113 ((u : ℤ), 1) = F.E.exi_113 (((u : ℤ) : ℚ), 1) := by
    simp only [ApproximateRootTranslations.exi_113, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_one]
  have h_loc_12571 : dist z ((k : ℝ≥0)⁻¹ • F.E.exi_113 (0, 1)) ≤ 2 := by rw [← e0]; exact derivation_eq_on_transcendence_basis
  have pol_105 : 0 ≤ isi_100 (F.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have hQ : isi_100 (F.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ^ 2 / k - 2 * isi_100 (F.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ≤
      (F.E.h A.mass).matrix_action_weight 1 z (ρ + 1) - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
    nlinarith [matrix_reduction_of_auxiliary_bounds, mul_le_mul_of_nonneg_right (short.trans h_loc_12571) pol_105]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) ^ 2 - 2 * (isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.exi_113 ((u : ℤ), 1))
          ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • z)) := by
    have h := (A.pl ℓ).bound_smul (k : ℝ≥0)⁻¹ 0 (F.exi_113 ((u : ℤ), 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • z))
    rw [Mri_100.scalar_action_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (isi_100 (F.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ^ 2 / k - 2 * isi_100 (F.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.exi_113 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_loc_24386 : isi_100 ((k : ℝ≥0)⁻¹ • F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation = isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : isi_100 ((k : ℝ≥0)⁻¹ • F.exi_113 ((u : ℤ), 1)).exists_maximal_ideal_of_valuation = isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, h_arg_700 F _ _ h_loc_8517 local_condition_of_mem_1, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (exists_iterate_stable_prime_subset (A.pl ℓ) _ _ z m _ _ h_loc_24386 hX1 derivation_eq_on_transcendence_basis hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem existence_condition_holds_3 : residue_field_condition_of_congruence := fun _ _ _ residue_pair_value_1 filtered_interpolant h_arg_700 => residue_condition_of_interpolation residue_pair_value_1 filtered_interpolant h_arg_700

end w_arith.E.ResidueIndices.InseparableResidueComparison.prime_weighted_distance_estimate
