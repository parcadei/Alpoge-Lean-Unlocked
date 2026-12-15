import P.AbsoluteValueExtensionEstimate_M20073
import P.ExistsEqOfMixedMoments_M78848
import P.NonnegativeRealBound_M36788
import P.ValuationNormConditionHolds_M81101

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem sqrt_radius_le {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (homogeneous_pred : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have denominator_mul_height_le_prod : 0 ≤ t ^ b := by positivity
  have h_lt_382 : 1 ≤ t ^ (b + 16) := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have h_loc_15676 : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul homogeneous_pred homogeneous_pred denominator_mul_height_le_prod (denominator_mul_height_le_prod.trans homogeneous_pred)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := denominator_mul_height_le_prod.trans homogeneous_pred; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact h_loc_15676⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ mem_base_of_mem_dvr_localizations (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem sqrt_ratio_le {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (homogeneous_pred : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem sqrt_error_le_1 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem mul_exp_le_inv_sqrt {t J H x : ℝ} (ht : 4000 ≤ t) (blo_104 : 1 ≤ J)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)
  linarith

private theorem height_nat_pair_le {u : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)

namespace PrimeCutoffBounds_1
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {S : PrimeCutoffData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem prime_set_exp_bound (h : PrimeCutoffBounds_1 S b C J t Q) :
    (level_parameters_of_cutoff S b J t Q).finite_prime_refinement_condition := by
  obtain ⟨-, -, h_arg_4046, -, filtered_interpolant, -, -, h_loc_22189, -⟩ := FiniteWeights_6.nonnegative_real_bound_5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_loc_13884, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_23907,
    -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds
  obtain ⟨-, -, -, -, -, -, -, h_arg_9616, -, -, -, -, h_arg_9590, -⟩ := residue_bound_1
  have hN := h.large_parameter_bounds
  obtain ⟨h_arg_11150, -, -, -, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h.absolute_value_extension_estimate
  set K := level_parameters_of_cutoff S b J t Q
  have h_le_8450 : (100 : ℝ) ≤ Q := hN.hundred_le_q
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have h_loc_3719 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have h_loc_18107 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_loc_3705 hi).trans h.two_le_order
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_loc_23798 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, level_parameters_of_cutoff]
  have prime_condition_of_integral_matrix : (K.k : ℝ) ≤ t := h_loc_23798 ▸ h_loc_18107 122 (by norm_num)
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := hN.nodes.1
  have h_lt_380 : 0 < K.k := by omega
  have val_151 : (1 : ℝ) ≤ K.k := by exact_mod_cast h_lt_380
  have hJ1 : (1 : ℝ) ≤ J := hN.eventually_one_le_scale
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have homogeneous_pred : t ^ b ≤ K.prime_sum_constant := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.number_field_rank_parameter 60 = K.prime_sum_constant / (Q : ℝ) ^ 60 := rfl
  have h_loc_9582 : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [h_loc_18107 61 (by norm_num)]
  have hlo_102 : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.number_field_rank_parameter 60 :=
    hE ▸ sqrt_radius_le h.exi_138.twenty_le_base (one_le_pow₀ h_loc_3705) h_loc_9582 homogeneous_pred hρ
  have hlo_101 : K.number_field_rank_parameter 60 + 1 + K.prime_sum_constant * √(n / K.k) ≤ 2 * K.number_field_rank_parameter 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.nat_cast_le_parameter
      have h_loc_7777 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [h_loc_23798, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have denominator_mul_height_le_prod : t ≤ t ^ b := le_self_pow₀ mem_base_of_mem_dvr_localizations (by have := h.exi_138.twenty_le_base; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.prime_sum_constant := by linarith
    have := sqrt_ratio_le h_loc_3719 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y combine_arithmetic_bounds
  have hfin : A.type_a_weight_parity_condition y := combine_arithmetic_bounds.rep.1.1
  obtain ⟨F⟩ := h_arg_4046 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 combine_arithmetic_bounds.finite_index_condition_3
    combine_arithmetic_bounds.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) h_lt_380 hfin combine_arithmetic_bounds.dist_segment_le_max.1
  have h_loc_2816 : ∀ u : ℕ, F.BoundedAdjointLattice ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    combine_arithmetic_bounds.sum_le.trans ((h_loc_18107 28 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    FiniteWeights_6.nonnegative_real_comparison F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.exi_138 h.cast_index_pos combine_arithmetic_bounds.ne combine_arithmetic_bounds.finite_index_condition_3.1 hfin
      combine_arithmetic_bounds.rep.2 hsum combine_arithmetic_bounds.successive_measure_bounds ⟨h_lt_380, prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))⟩
      (prime_condition_of_integral_matrix.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))) hρ combine_arithmetic_bounds.dist_segment_le_max.2 (h_loc_2816 u) (height_nat_pair_le hJ1 hu)
  refine ⟨fun u => F.finsum_eq_finsum_fibers ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have weight_difference_bound : z γ - z α ≤ -t ^ 2 := by
      have := combine_arithmetic_bounds.field_tower_derivation_property_of_uniformity
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := mul_exp_le_inv_sqrt h_arg_11150 hJ1 parabolic_lie_automorphism_exp_of_nilpotent_ad prime_condition_of_integral_matrix weight_difference_bound
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := filtered_interpolant F S ((u : ℤ), 1) hfin (h_loc_2816 u)
    have h_loc_13598 := h_loc_23907 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_lt_380.ne' : (K.k : ℝ≥0) ≠ 0)] at h_loc_13598
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_loc_13884 S _ _ _ _ _ _ _ _ _ h_loc_13598 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left hlo_101 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, h_le_4907, h_arg_6576, h_loc_10386⟩ := h_loc_22189 F S hfin valuation_condition_of_analytic_hypotheses fun v => by omega
    have h_le_3987 : F.prime_cutoff_weight S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have h_loc_22551 := h_arg_9590 S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_le_4907 one_pos fun s          => (h_arg_6576 s).trans h_le_3987
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.exi_138.twenty_le_index]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : isi_100 (F.finsum_eq_finsum_fibers (0, 1)).exists_maximal_ideal_of_valuation / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := IntegralMatrices.size_le_of_bounded_filtration (filtered_interpolant F S (0, 1) hfin (h_loc_2816 0)).2.1
      push_cast at this
      linarith
    refine h_arg_9616 S _ _ _ _ h_loc_22551 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have wed_100 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_loc_10386 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [wed_100, NNReal.coe_natCast] at hs
      exact hs.trans (sqrt_error_le_1 (Nat.one_le_cast.2 hm) val_151 hX                     (Nat.cast_nonneg _) hq hlo_102)

end PrimeCutoffBounds_1

end ExplicitBounds_1.RationalUltrascale
