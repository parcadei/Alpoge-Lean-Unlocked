module

public import P.SeparatedScaleBounds_M23067
public import P.CartierImageOfWeightedFiber_M35879
public import P.WeightedProductBound_M65956
public import P.AdicLiftingOfNonempty_M36123
public import P.ExponentialMomentLe_M17033
public import P.DistReductionZeroLeZero_M58125
public import P.IndependentSumMatrixEstimate_M99878
public import P.ExistsUniformWeightPowerBound_M00188
public import P.ResidueWeightEqSucc_M71103
public import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

variable {Γ : Type} [Fintype Γ]

private theorem exp_integral_product_bound {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, isi_100 (u i) ≤ c)
    (h_arg_14411 : ∫ t, Real.exp (s * t) ∂(prime_power_fiber_scaling_finset_sum Finset.univ u).exists_computable_theta_level = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(prime_power_fiber_scaling_finset_sum Finset.univ u).exists_computable_theta_level ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := paired_integrals_unit w.A
  have bounded_field_representation_one : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := FiniteMeasureSum_1.adic_lifting_of_nonempty hm (u i)
    refine FiniteMeasureSum_1.exponential_moment_le (FiniteMeasureSum_1.abs_le_ae_of_filtration_level hm (hu i).range)
      (by rw [FiniteMeasureSum_1.integral_theta_level_eq_action]; exact (hu i).mean) ?_ hs
    rw [← Mri_100.norm_sq_eq_integral_sq]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) (hn i) 2
  rw [h_arg_14411]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => bounded_field_representation_one i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem separated_scale_height_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) {y : Inv_100 w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) (hν : specialized_height_data y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    cartier_image_condition (Inv_100.wei_100 fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ h_le_5730
  obtain ⟨X, hX, u, hu, hdu, h_loc_6260, hrange, h_loc_21451, hdist, h_arg_14411⟩ := FiniteMeasureSum_1.weighted_product_bound_2 h N X₀ h_le_5730
  refine cartier_image_of_weighted_fiber _ X hX ?_ X₀ h_le_5730
  have hm := paired_integrals_unit w.A
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have h_loc_15766 := hr.log_identity
  have h_loc_20382 : 0 < S₁ := by linarith
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_6312 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_loc_20382]
    linarith [Real.exp_one_lt_d9]
  set B := prime_power_fiber_scaling_finset_sum Finset.univ u with h_arg_4920
  set Y := (Inv_100.wei_100 fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with lie_103 | h_le_1119
  ·
    subst lie_103
    have hB0 : B = 0 := by simp [h_arg_4920, prime_power_fiber_scaling_finset_sum]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  have h_loc_12881 : 1 ≤ S₁ := by linarith
  have h_ne_zero_660 : S₁ ≠ 0 := h_loc_20382.ne'
  have h_ne_zero_1229 : (N : ℝ) ≠ 0 := by linarith
  have h_le_7972 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have h_le_7863 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hlo_118 : 0 ≤ R := (hu ⟨0, h_le_1119⟩).range.nonneg_of_filtration_level hm
  have h_le_1001 : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, h_le_1119⟩)
  have h_loc_9633 : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, isi_100 (u i) ≤ c := fun i => by have := h_loc_6260 i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with h_arg_579
  have hs0 : 0 < s := by rw [h_arg_579]; exact one_div_pos.2 hpos
  have h_lt_54 : s * R ≤ 1 := by
    rw [h_arg_579, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have h_mem_1729 : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have h_ne_zero_924 : c + 1 ≠ 0 := hc1.ne'
      rw [h_arg_579, div_pow, mul_pow, h_le_7863]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [h_mem_1729]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := exp_integral_product_bound hu hnc (h_arg_14411 s) (by rw [abs_of_pos hs0]; exact h_lt_54)
  have hq := exp_integral_product_bound hu hnc (h_arg_14411 (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact h_lt_54)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with h_arg_14208
  have height_bound_prod : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_7972 (by linarith)) h_le_6312
  have adj_101 : 0 ≤ T := by rw [h_arg_14208]; linarith
  have h_loc_23778 : s * T = 9 * Real.log S₁ := by
    rw [h_arg_579, h_arg_14208, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have h_le_3629 := FiniteMeasureSum_1.dist_prime_approximation_sq_bound hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ adj_101, h_loc_23778] at h_le_3629
  have h_loc_8116 : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log h_loc_20382]
  have h_loc_1336 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have h_loc_19003 : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR hlo_118 h_loc_20382.le
    rw [sq]
    exact this
  have h_le_4224 : 0 ≤ (N : ℝ) * R := by positivity
  have h_loc_6710 : 0 < S₁ ^ 9 := pow_pos h_loc_20382 9
  set automorphy_factor_submodule := T.toNNReal with h_loc_13634
  set ε := dist B (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) with h_arg_3884
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, h_loc_8116] at h_le_3629
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 h_loc_6710).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := h_le_3629
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ h_le_4224 h_loc_19003 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have tan_101 : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have rat_norm_inv_two_le_one : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos h_loc_20382 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ h_loc_12881 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos h_loc_20382 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self tan_101 hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.exists_bounded_degree_coefficients
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have h_mem_2232 : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, wed_100, h_loc_21411, -⟩ := com_125.simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => h_mem_2232) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at wed_100
  have hz := IsRat.prime_weight_bound_of_uniform_estimate w.exists_bihomogeneous_coordinates wed_100 automorphy_factor_submodule
  have d2 : dist (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) ≤ 1 / S := by
    have := (Mri_100.lipschitz_scaled_projection automorphy_factor_submodule).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have h_cont_63 : |(v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).mul_volume_ball_le_lintegral_of_circle_average| ≤ 1 / S + ε := by
    have h₁ := Mri_100.abs_sub_le_dist_of_normalized hm (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) B
    rw [h_loc_21451, sub_zero] at h₁
    have h₂ := dist_triangle (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) B
    rw [dist_comm (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) B] at h₂
    linarith
  have d1 : dist (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).exists_maximal_ideal_of_valuation (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) = |(v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).mul_volume_ball_le_lintegral_of_circle_average| := by
    rw [dist_comm]
    exact number_field_zeta_condition.RealScaleEstimates.dist_normalized_eq_abs_shift hm _
  have h_loc_2220 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) h_loc_20382.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ h_loc_12881 (by norm_num)
    linarith
  have h_mem_1862 : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) h_loc_2220
  have h_loc_18716 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have h_loc_456 : 1 / S₁ ≤ 1 := by rw [div_le_one h_loc_20382]; linarith
  refine ⟨(v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).exists_maximal_ideal_of_valuation, hz.mono ?_ ?_, ?_⟩
  · rw [h_loc_13634, Real.coe_toNNReal _ adj_101, h_arg_14208]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have h_loc_9251 : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ h_loc_19003 h_le_4224 h_loc_20382.le
      have h_le_5141 : S₁ ≤ S₁ ^ 3 := le_self_pow₀ h_loc_12881 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, h_loc_9251, h₀, h_le_5141, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ h_loc_12881 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos h_loc_20382 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos h_loc_20382 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb h_le_6265
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).exists_maximal_ideal_of_valuation (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) B
    have h₄ := dist_triangle (v.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule).exists_maximal_ideal_of_valuation B Y
    rw [dist_comm (B.prime_weight_bound_of_uniform_estimate automorphy_factor_submodule) B] at h₃
    linarith only [h₃, h₄, d1, d2, h_cont_63, hε, h_mem_1862, h_loc_18716, hdist, h_arg_3884, (one_div_pos.2 h_loc_20382).le]

end FiniteIndexData

end ExtendedRiemannHypothesis_1
