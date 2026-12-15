import P.AbsoluteValueExtensionEstimate_M20073
import P.NonnegativeRealBound_M36788
import P.PrimeLipschitzCriteria_M44023
import P.ValuationNormConditionHolds_M81101

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem exponential_decay_le_inv_sqrt {J t k x : ℝ} (blo_104 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ blo_104
  have mul_vec_mem_kernel : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad parabolic_lie_automorphism_exp_of_nilpotent_ad e0 mul_vec_mem_kernel) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem height_pair_le_power {J : ℝ} (blo_104 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem quadratic_exponential_bound {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (val_151 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h_le_6153 : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) (blo_104 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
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
  rcases Nat.eq_zero_or_pos X with rfl | h_lt_565
  · simpa using h_loc_16021.le
  have h_loc_5511 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_lt_565
  have h_loc_9650 : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have le_one_sub_inv_mul : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have exh_100 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (h_lt_806 ▸ h_loc_9650)).trans h_le_8402
  have hle_124 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have h_loc_12085 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have h_le_4175 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht h_loc_12085 (by positivity) (by linarith)) exh_100 hle_124 (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right height_pair_one (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := h_lt_806 ▸ h_le_4175

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}

private theorem log_bound_add_error_le_double (h : K.LargeParameterBounds) (homogeneous_pred : (K.Q : ℝ) ^ 61 ≤ K.prime_sum_constant)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.number_field_rank_parameter 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.number_field_rank_parameter 60 := by
  have h_le_2780 : 1 ≤ K.number_field_rank_parameter 61 := (one_le_div (h.q_pow_pos 61)).2 homogeneous_pred
  have m := h.hundred_mul_scale_le (i := 60) (j := 61) (by norm_num)
  have hQ := h.q_pow_pos 120
  have h_le_2297 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.q_pow_pos 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.q_pow_pos 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.nat_cast_le_parameter (mul_le_mul_of_nonneg_right h.hundred_le_q hQ.le)
            (mul_pos (by norm_num) hQ).le h.re_quadratic_form_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_le_2297.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.number_field_rank_parameter 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.prime_constant_pos.le
      _ = K.number_field_rank_parameter 60 / 10 := by simp only [number_field_rank_parameter]; ring
  linarith

end LevelParameters

namespace PrimeCutoffBounds_1
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {S : PrimeCutoffData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem prime_family_exp_condition (h : PrimeCutoffBounds_1 S b C J t Q) :
    (level_parameters_of_cutoff S b J t Q).finite_prime_valuation_condition := by
  obtain ⟨-, -, h_arg_4046, residue_pair_value_1, filtered_interpolant, -⟩ := FiniteWeights_6.nonnegative_real_bound_5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_loc_13884, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_23907,
    -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds
  have hN := h.large_parameter_bounds
  obtain ⟨h_arg_11150, h_arg_879, -, htJ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h.absolute_value_extension_estimate
  set K := level_parameters_of_cutoff S b J t Q
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.hundred_le_Q : 1 ≤ Q)
  have h_loc_18107 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_loc_3705 hi).trans h.two_le_order
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_loc_23798 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, level_parameters_of_cutoff]
  have prime_condition_of_integral_matrix : (K.k : ℝ) ≤ t := h_loc_23798 ▸ h_loc_18107 122 (by norm_num)
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := hN.nodes.1
  have h_lt_380 : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.eventually_one_le_scale
  have h_loc_20167 : (9 : ℝ) ≤ J := by
    have := hN.scale_power_mul_succ_le
    have := pow_le_pow_right₀ h_loc_3705 (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.hundred_le_Q
    simp only [K, level_parameters_of_cutoff] at *
    linarith
  have h_loc_6665 : (K.Q : ℝ) ^ 61 ≤ K.prime_sum_constant :=
    (h_loc_18107 61 (by norm_num)).trans ((le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans h_arg_879)
  intro σ _ _ Z z α γ a y combine_arithmetic_bounds
  have hfin : A.type_a_weight_parity_condition y := combine_arithmetic_bounds.rep.1.1
  obtain ⟨F⟩ := h_arg_4046 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 combine_arithmetic_bounds.finite_index_condition_3
    combine_arithmetic_bounds.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    h_lt_380 hfin combine_arithmetic_bounds.dist_segment_le_max.1
  have h_loc_2816 : ∀ s : ℕ, F.BoundedAdjointLattice (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.finsum_eq_finsum_fibers (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have weight_difference_bound : z γ + t ^ 2 ≤ z α := combine_arithmetic_bounds.field_tower_derivation_property_of_uniformity
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      exponential_decay_le_inv_sqrt hJ1 (by linarith) prime_condition_of_integral_matrix parabolic_lie_automorphism_exp_of_nilpotent_ad (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      combine_arithmetic_bounds.sum_le.trans ((h_loc_18107 28 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have h_lt_92 : (K.k : ℝ) ≤ t ^ 9 := prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h_loc_10401 : (K.k : ℝ) ≤ t ^ 10 := prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := FiniteWeights_6.nonnegative_real_comparison F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.exi_138
        h.cast_index_pos
      combine_arithmetic_bounds.ne combine_arithmetic_bounds.finite_index_condition_3.1 hfin combine_arithmetic_bounds.rep.2 hsum combine_arithmetic_bounds.successive_measure_bounds
      ⟨h_lt_380, h_lt_92⟩ h_loc_10401 hρ combine_arithmetic_bounds.dist_segment_le_max.2 (h_loc_2816 s) (height_pair_le_power h_loc_20167 s hs)
    have fib := filtered_interpolant F S (-(s : ℤ), 1) hfin (h_loc_2816 s)
    have h_loc_13598 := h_loc_23907 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_lt_380.ne' : (K.k : ℝ≥0) ≠ 0)] at h_loc_13598
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_loc_13884 S _ _ _ _ _ _ _ _ _ h_loc_13598 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (LevelParameters.log_bound_add_error_le_double hN h_loc_6665 h_loc_23798) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have zero_dependent_over_transport : F.integral_tuple_of_filtration.uniform_polynomial_criterion (0, 1) := by simpa [eventually_bounded_family_relation_of_mem_adjoin] using residue_pair_value_1 F (0, 1) (by simpa using h_loc_2816 0)
    have h_loc_1047 : F.integral_tuple_of_filtration.uniform_polynomial_criterion (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [eventually_bounded_family_relation_of_mem_adjoin] using residue_pair_value_1 F _ (h_loc_2816 s)
    obtain ⟨c, hc1, nor_101, hc3⟩ := PrimeCounting_1.prime_lipschitz_criteria.unimodular_tuple_condition A d K.k F.integral_tuple_of_filtration (-(s : ℤ)) u G
        L a₀ valuation_condition_of_analytic_hypotheses (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) zero_dependent_over_transport h_loc_1047 hL
    refine ⟨c, hc1, nor_101, ?_⟩
    have e0 : F.finsum_eq_finsum_fibers (-((0 : ℕ) : ℤ), 1)        = F.integral_tuple_of_filtration.exi_113 (0, 1) :=
        by simp [FiniteWeights_6.ConfigurationTranslations.finsum_eq_finsum_fibers,          eventually_bounded_family_relation_of_mem_adjoin]
    have eval_sum_smul_basis : F.finsum_eq_finsum_fibers (-(s : ℤ), 1) = F.integral_tuple_of_filtration.exi_113 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [FiniteWeights_6.ConfigurationTranslations.finsum_eq_finsum_fibers,          eventually_bounded_family_relation_of_mem_adjoin, Int.cast_one]
    dsimp only
    rw [e0, eval_sum_smul_basis]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.integral_tuple_of_filtration.z v) = d.D y := fun v => by
      rw [F.point_eq_translation_smul v]
      exact d.degree_invariant_of_weight_parity (F.translation v) hfin
    have h_loc_4634 : F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons = K.k * K.ρ₀ := by
      simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.r_eq_of_denominator_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h_le_6153 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans htJ
    have htail := quadratic_exponential_bound (by linarith) h_lt_380 prime_condition_of_integral_matrix hX h_le_6153 parabolic_lie_automorphism_exp_of_nilpotent_ad hJ1
    have h_loc_11169 : K.J = J := rfl
    unfold PrimeCounting_1.unimodular_tuple_height
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_4634,
      F.bounded_weight_decomposition, h_loc_11169]
    linarith

end PrimeCutoffBounds_1

end ExplicitBounds_1.RationalUltrascale
