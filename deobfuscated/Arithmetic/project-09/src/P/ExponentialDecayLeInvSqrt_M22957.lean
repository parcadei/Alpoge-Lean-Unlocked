import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel

theorem exponential_decay_le_inv_sqrt {J t k x : ℝ} (blo_104 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h_loc_16021 : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ blo_104
  have mul_vec_mem_kernel : 0 ≤ J⁻¹ := inv_nonneg.2 h_loc_16021.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad parabolic_lie_automorphism_exp_of_nilpotent_ad e0 mul_vec_mem_kernel) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem height_pair_le_power {J : ℝ} (blo_104 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h_loc_16021 : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h_loc_16021, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem quadratic_exponential_bound {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (val_151 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h_le_6153 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹)
    (blo_104 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have h_loc_16021 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have h_lt_806 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021.le]
    norm_num
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have height_pair_one : t ^ 2 ≤ w := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans h_le_6153
  have hw1 : 1 ≤ w := (one_le_pow₀ mem_base_of_mem_dvr_localizations).trans height_pair_one
  have h_le_8402 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp h_loc_16021]
    rw [Real.exp_neg] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    exact (inv_le_inv₀ (Real.exp_pos t) h_loc_16021).1 parabolic_lie_automorphism_exp_of_nilpotent_ad
  rcases Nat.eq_zero_or_pos X with h_loc_24386 | h_lt_565
  · subst h_loc_24386
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have h_loc_5511 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_lt_565
  have h_loc_12445 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have le_one_sub_inv_mul : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have exh_100 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [h_lt_806]; linarith)).trans h_le_8402
  have hle_124 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg h_loc_12445
  have h_loc_12085 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) exh_100 hle_124 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right height_pair_one (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := h_lt_806.symm


namespace BlockMatrixModel
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : BlockMatrixModel d n}

theorem square_root_error_bound (h : K.ScaleSeparationBounds_1) (homogeneous_pred : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.eval_append_rename_right 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.eval_append_rename_right 60 := by
  have h_le_2780 : 1 ≤ K.eval_append_rename_right 61 := (one_le_div (h.prime_pow_pos 61)).2 homogeneous_pred
  have m := h.hundred_mul_later_le_earlier (i := 60) (j := 61) (by norm_num)
  have hQ := h.prime_pow_pos 120
  have h_le_2297 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.prime_pow_pos 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.prime_pow_pos 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.nat_cast_le_q (mul_le_mul_of_nonneg_right h.hundred_le_scale_1 hQ.le) (mul_pos (by norm_num) hQ).le h.re_quadratic_form_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_le_2297.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.eval_append_rename_right 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.eventually_lambda_pos.le
      _ = K.eval_append_rename_right 60 / 10 := by simp only [BlockMatrixModel.eval_append_rename_right]; ring
  linarith

end BlockMatrixModel

theorem nonnegative_logarithm_estimate : nonnegative_scale_condition := by
  intro logarithmic_bound_data h_loc_24806 h_loc_86 A d n S b C J t Q hpre
  have h_le_1681 : ResidueIndices.mordell_prime_power_condition := by have k := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at k; casesm* _ ∧ _; assumption
  have residue_pair_value_1 : ResidueIndices.prime_reduction_condition_1 := by have k := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at k; casesm* _ ∧ _; assumption
  have filtered_interpolant : ResidueIndices.modular_congruence_condition := by have k := logarithmic_bound_data.fib; unfold ResidueIndices.prime_residue_property at k; casesm* _ ∧ _; assumption
  have h_loc_13884 : modular_action_condition := by have k := logarithmic_bound_data.rep; unfold prime_residue_class_condition_1 at k; casesm* _ ∧ _; assumption
  have h_loc_23907 : modular_growth_condition_1 := by have k := logarithmic_bound_data.rep; unfold prime_residue_class_condition_1 at k; casesm* _ ∧ _; assumption
  have hNF : ResidueIndices.modular_prime_condition_6 := logarithmic_bound_data.modular_generating_condition_holds
  have h_le_2747 : BlockNormalForm.degree_bound_of_mem_box_1 := logarithmic_bound_data.exact.valuation_extension_of_approximation
  have hN := h_loc_86 S b C J t Q hpre
  obtain ⟨h_arg_11150, h_arg_879, -, htJ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_loc_24806 S b C J t Q hpre
  set K := block_model_of_quotient S b J t Q with hK
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.hundred_le_Q : 1 ≤ Q)
  have h_loc_18107 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ h_loc_3705 hi).trans hpre.two_le_order
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_loc_23798 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have prime_condition_of_integral_matrix : (K.k : ℝ) ≤ t := h_loc_23798 ▸ h_loc_18107 122 (by norm_num)
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := hN.nodes.1
  have h_lt_380 : 0 < K.k := by omega
  have h_loc_10616 : (Q : ℝ) ^ 60 ≤ J := hN.scale_power_mul_succ_le
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ h_loc_3705).trans h_loc_10616
  have h_loc_20167 : (9 : ℝ) ≤ J := by
    have h_loc_18083 : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.hundred_le_Q
    have := pow_le_pow_right₀ h_loc_3705 (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have h_loc_6665 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (h_loc_18107 61 (by norm_num)).trans ((le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans h_arg_879)
  intro σ _ _ Z z α γ a y combine_arithmetic_bounds
  have hfin : A.type_a_weight_parity_condition y := combine_arithmetic_bounds.exists_finite_level_representatives.1.1
  obtain ⟨F⟩ := h_le_1681 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 combine_arithmetic_bounds.finite_index_condition_3 combine_arithmetic_bounds.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_lt_380 hfin combine_arithmetic_bounds.dist_segment_le_max.1
  have h_loc_2816 : ∀ s : ℕ, F.AffineRelationSystem (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.exi_113 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have weight_difference_bound : z γ + t ^ 2 ≤ z α := combine_arithmetic_bounds.field_tower_derivation_property_of_uniformity
      exact exponential_decay_le_inv_sqrt hJ1 (by linarith) prime_condition_of_integral_matrix parabolic_lie_automorphism_exp_of_nilpotent_ad (by linarith)
    have h_loc_19600 : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := height_pair_le_power h_loc_20167 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      combine_arithmetic_bounds.sum.trans ((h_loc_18107 28 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
    have h_lt_92 : (K.k : ℝ) ≤ t ^ 9 := prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h_loc_10401 : (K.k : ℝ) ≤ t ^ 10 := prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.exi_138 hpre.cast_index_pos combine_arithmetic_bounds.ne
      combine_arithmetic_bounds.finite_index_condition_3.1 hfin combine_arithmetic_bounds.exists_finite_level_representatives.2 hsum combine_arithmetic_bounds.rel_index_eq_map_mul_ker ⟨h_lt_380, h_lt_92⟩ h_loc_10401 hρ combine_arithmetic_bounds.dist_segment_le_max.2 (h_loc_2816 s) h_loc_19600
    have fib := filtered_interpolant F S (-(s : ℤ), 1) hfin (h_loc_2816 s)
    have h2 := h_loc_23907 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_lt_380.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine h_loc_13884 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (BlockMatrixModel.square_root_error_bound hN h_loc_6665 h_loc_23798) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have h_le_210 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have zero_dependent_over_transport : F.E.uniform_polynomial_criterion (0, 1) := by simpa [eventually_bounded_family_relation_of_mem_adjoin] using residue_pair_value_1 F (0, 1) (by simpa using h_loc_2816 0)
    have h_loc_1047 : F.E.uniform_polynomial_criterion (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [eventually_bounded_family_relation_of_mem_adjoin] using residue_pair_value_1 F _ (h_loc_2816 s)
    obtain ⟨c, hc1, nor_101, hc3⟩ := h_le_2747 A d K.k F.E (-(s : ℤ)) u G L a₀ valuation_condition_of_analytic_hypotheses (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) zero_dependent_over_transport h_loc_1047 hL
    refine ⟨c, hc1, nor_101, ?_⟩
    have e0 : F.exi_113 (-((0 : ℕ) : ℤ),     1) = F.E.exi_113 (0, 1) := by simp [ResidueIndices.ApproximateRootTranslations.exi_113, eventually_bounded_family_relation_of_mem_adjoin]
    have eval_sum_smul_basis : F.exi_113 (-(s : ℤ), 1) = F.E.exi_113 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [ResidueIndices.ApproximateRootTranslations.exi_113, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_one]
    show (L : ℝ) * ArithmeticHypotheses.subobject_comparison_value A u G     ((F.exi_113 (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.exi_113 (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.exi_113 (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, eval_sum_smul_basis]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.scaled_pair_sum v]
      exact d.degree_invariant_of_weight_parity (F.g v) hfin
    have h_loc_4634 : F.E.arithmetic_compatibility_of_three_comparisons = K.k * K.ρ₀ := by
      simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have h_le_6153 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans htJ
    have htail := quadratic_exponential_bound (by linarith) h_lt_380 prime_condition_of_integral_matrix hX h_le_6153 parabolic_lie_automorphism_exp_of_nilpotent_ad hJ1
    have h_loc_11169 : K.J = J := rfl
    unfold BlockNormalForm.conjugate_point_condition
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_4634, F.bounded_weight_decomposition, h_loc_11169]
    linarith

end w_arith.E.RationalUltrascale
