import P.SqrtRadiusLe_M73982

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem nnreal_log_bound_1 : nonnegative_real_condition := by
  intro logarithmic_bound_data log_exp_identity log_condition_1 A d n S b C J t Q pre
  have exists_derivation_extension_of_separable : ResidueIndices.mordell_prime_power_condition := by
    have h := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at h; casesm* _ ∧ _; assumption
  have modular_congruence_of_prime_reduction : ResidueIndices.modular_congruence_condition := by
    have h := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at h; casesm* _ ∧ _; assumption
  have residue_condition_of_interpolation : ResidueIndices.prime_weighted_distance_estimate := by
    have h := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at h; casesm* _ ∧ _; assumption
  have finite_type_theorem : modular_action_condition := by
    have h := logarithmic_bound_data.rep; unfold prime_residue_class_condition_1 at h; casesm* _ ∧ _; assumption
  have h_loc_3369 : modular_growth_condition_1 := by
    have h := logarithmic_bound_data.rep; unfold prime_residue_class_condition_1 at h; casesm* _ ∧ _; assumption
  have prime_natural_bound : prime_residue_condition_83 := by
    have h := logarithmic_bound_data.exists_uniform_growth_constants; unfold prime_residue_condition_7 at h; casesm* _ ∧ _; assumption
  have prime_finset_theorem : prime_residue_condition_63 := by
    have h := logarithmic_bound_data.exists_uniform_growth_constants; unfold prime_residue_condition_7 at h; casesm* _ ∧ _; assumption
  have h_loc_12191 : ResidueIndices.modular_prime_condition_6 := logarithmic_bound_data.modular_generating_condition_holds
  have hpb := log_exp_identity S b C J t Q pre
  have h_loc_17708 := log_condition_1 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.hundred_le_Q
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have analytic_estimate_of_local_bounds : 4000 ≤ t := hpb.1
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.exi_138.scale_power_mul_succ_le]
  have homogeneous_pred : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have h_loc_19348 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
      _ ≤ t := pre.two_le_order
  have denominator_mul_height_le_prod : t ≤ t ^ b := le_self_pow₀ mem_base_of_mem_dvr_localizations (by have := pre.exi_138.twenty_le_exponent; omega)
  have prime_condition_of_integral_matrix : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ h_loc_3705 (by norm_num)).trans pre.two_le_order
  have val_151 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ h_loc_3705
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have torsion_points_modular_matrix_property : (block_model_of_quotient S b J t Q).eval_append_rename_right 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have hlo_102 : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    sqrt_radius_le pre.exi_138.twenty_le_exponent (one_le_pow₀ h_loc_3705) h_loc_19348 homogeneous_pred hρ (Nat.cast_nonneg _)
  have h_loc_2302 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine sqrt_ratio_le (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.scale_error_le_fourth_pow
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.type_a_weight_parity_condition y := hc.exists_finite_level_representatives.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_572 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_145 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have h_le_6503 : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have hle_101 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.hundred_le_Q; omega)
  obtain ⟨F⟩ := exists_derivation_extension_of_separable Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.finite_index_condition_3 hc.ne h_inj_145 h_le_6503 hle_101 hy hc.dist_segment_le_max.1
  have h_loc_2816 : ∀ u : ℕ, F.AffineRelationSystem ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := h_lt_572 v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ h_loc_3705 (by norm_num : 28 ≤ 200)).trans pre.two_le_order).trans
      (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
  have h_lt_92 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨hle_101, prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))⟩
  have h_loc_6813 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    h_loc_12191 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.exi_138 pre.cast_index_pos hc.ne hc.finite_index_condition_3.1 hy hc.exists_finite_level_representatives.2 hsum hc.rel_index_eq_map_mul_ker h_lt_92
      h_loc_6813 hρ hc.dist_segment_le_max.2 (h_loc_2816 u) (height_nat_pair_le hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.field_tower_derivation_property_of_uniformity; change z γ + t ^ 2 ≤ z α at this; linarith
    have := mul_exp_le_inv_sqrt analytic_estimate_of_local_bounds hJ1 hpb.2.2.2.2 prime_condition_of_integral_matrix hx
    linarith
  refine ⟨fun u => F.exi_113 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := modular_congruence_of_prime_reduction F S ((u : ℤ), 1) hy (h_loc_2816 u)
    refine ⟨⟨hff.1, weighted_atlas_transform.is_bounded_integral_filtration.mono hff.2.1 (le_trans h_loc_17708.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := h_loc_3369 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine finite_type_theorem S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, torsion_points_modular_matrix_property]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, h_le_4907, h_arg_6576, h_loc_10386⟩ := residue_condition_of_interpolation F S hy
      (le_trans (by have := pre.hundred_le_Q; omega) (Nat.le_self_pow (by norm_num) Q)) h_lt_572
    have h_le_3987 : F.norm_sum_le_homogeneous_card S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have h_loc_22551 := prime_finset_theorem S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_le_4907 one_pos fun s => (h_arg_6576 s).trans h_le_3987
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.exi_138.scale_power_mul_succ_le]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      IntegralMatrices.size_le_of_bounded_filtration (modular_congruence_of_prime_reduction F S (0, 1) hy (h_loc_2816 0)).2.1
    rw [Nat.cast_mul] at hX
    have h_loc_3096 : isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine prime_natural_bound S _ _ _ _ h_loc_22551 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [MetricCone.zero_smul']
    · have wed_100 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_loc_10386 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [wed_100, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [torsion_points_modular_matrix_property]
      exact sqrt_error_le_1 (Nat.one_le_cast.2 hm) val_151 h_loc_3096 (Nat.cast_nonneg _) (h_le_4907 q) hq hlo_102

end w_arith.E.RationalUltrascale
