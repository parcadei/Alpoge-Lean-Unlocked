module

public import P.ExistsChartForParameterFiber_M97304
public import P.SiegelScaleEstimate_M48164
public import P.LargeScaleParameterBound_M10503
public import P.InvariantPairFamilyBound_M75976
public import P.AdmissibleWeightScaleBound_M11096
public import P.UniformizationDisjointIndices_M68543
public import P.InvariantPairApproximationEstimate_M51747
public import P.FiltrationDistanceEstimate_M36316
public import P.NormAddLe_M54203
public import P.UpInjective_M45275
public import P.MapFinsetSum_M10057
public import P.LeOfSqLeSqNonneg_M81948

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData
open ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17 ExtendedRiemannHypothesis_1.complex_period_condition.PrimePeriodSums

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def sign_order_of_weights (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : SignOrderData r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def invariant_family_of_approximations {sc : RationalUltrascale} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) :
    Inv_100 w (∀ α, ZMod (Q α)) :=
  Inv_100.wei_100 fun α => Inv_100.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toEquivariantApproximation.toInv_100

def marked_fiber_observable (P : Nat.Primes) (n : ℕ) (a : Φ → SignOrderData r) (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : marked_geometric_fiber) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then prime_power_fiber_scaling_finset_sum Finset.univ fun φ => optional_residue_weight (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem invariant_approximation_of_modular_divisibility {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    (hst : ∀ α, nonnegative_function_family_bound sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full_1.siegel_scale_estimate sc (sc.τ / sc.T) (eval2_pderiv_sum_smul_map Q' v ρ₀ (invariant_family_of_approximations ρ₀ J))
      (fun P E => marked_fiber_observable P sc.n (sign_order_of_weights ρ₀ g) E v) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  show Full_1.siegel_scale_estimate sc (sc.τ / sc.T) (eval2_pderiv_sum_smul_map Q' v ρ₀ (product_siegel_family ρ₀ J))
    (fun P E => fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v) (prime_power_residue_family_condition.neg_mul_error_bound sc 5)
  obtain ⟨trace_nondegenerate, h_loc_4200, h_le_2983, hB, h_loc_7603⟩ := fifth_error_exp_bounds aev_102
  have h_loc_16069 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by rw [h_le_2983]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by rw [h_loc_4200]; exact (Real.exp_pos _).le
  have h_loc_13512 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 2 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 8 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by linarith only [h_loc_16069]
  intro X hX
  obtain ⟨base_point_ideal, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, h_loc_15116⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (Q α)) hX.1
  obtain ⟨valuation_submonoid, h_loc_4218⟩ := hA₁.1
  have h₁ : siegel_uniformization_1 (exi_114 X A₁) := uniform_pair_iff.2 ⟨hX, hA₁, h_loc_15116.symm⟩
  have hI : DependsOn (exi_114 X A₁) ((base_point_ideal ∪ valuation_submonoid : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union hIX h_loc_4218
  obtain ⟨A₂, I₁, hd, hA₂, h_arg_4754⟩ := finsupp_dual_coordinate_relation (∀ α, ZMod (Q α)) (base_point_ideal ∪ valuation_submonoid)
  have hI₁ : DependsOn A₂ (I₁ : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_arg_4754
  have h₂ : siegel_uniformization_1 (exi_114 X A₂) :=
    uniform_pair_iff.2 ⟨hX, hA₂, indep_of_disjoint_supports hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := ResidueMeasure_13.invariant_pair_approximation_estimate_2 aev_102 v wed_100 ρ₀ hρ J hst hg hQ hQ' exh_100 hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := ModularPeriodPairs.invariant_pair_family_bound_1 aev_102 v wed_100 ρ₀ hρ J hst hg hQ hQ' exh_100 hnm X A₁ h₁
  have h_loc_12400 := ResidueAverage.uniformization_disjoint_indices v ρ₀ (product_siegel_family ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_loc_18088 := (eval2_pderiv_sum_smul_map Q' v ρ₀ (product_siegel_family ρ₀ J)).fix X hX
  generalize (eval2_pderiv_sum_smul_map Q' v ρ₀ (product_siegel_family ρ₀ J)).Y X = z at h_loc_12400 h_loc_18088 ⊢
  generalize siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₁) = y₁ at h_loc_12400 hG hPa
  generalize siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₂) = y₂ at h_loc_12400 hG
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hG hPa) h_loc_13512 ?_
  rintro P h_loc_14536 ⟨h_loc_7162, h_arg_9073⟩ E hE h_loc_16937
  beta_reduce
  have weight_difference_bound := h_loc_7162 E hE h_loc_16937
  have hpa := h_arg_9073 E hE h_loc_16937
  have hpr := PrimeResidueMembership.admissible_weight_scale_bound (w := w) aev_102 v wed_100 ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P h_loc_14536 E hE h_loc_16937
  obtain ⟨height_comparison_of_auxiliary_hypotheses, h_mem_1963, hip⟩ :=
    PrimeDistribution_14.admissible_weight_measure_bound (w := w) aev_102 v wed_100 ρ₀ hρ hst hg hQ' exh_100 hnm X A₁ h₁ P h_loc_14536 E hE h_loc_16937
  clear h_loc_7162 h_arg_9073 hG hPa
  generalize fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v = t at hpa hpr height_comparison_of_auxiliary_hypotheses hip ⊢
  generalize prime_residue_transform (w := w) P ρ₀ A₁ = has_bounded_polynomial_representation at weight_difference_bound hpa hpr h_mem_1963 hip
  have h_loc_6445 : ∀ u, isi_100 ((w.core P).exi_102 u) = isi_100 u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).relation_at_zero, (w.core P).coordinate_map_isometry.dist_eq]
  have hm0 : 0 ≤ isi_100 has_bounded_polynomial_representation := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_le_5484 : 0 ≤ isi_100 ((w.core P).exi_102 t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_loc_17549 : bou_100 X (w.A.map_105 P z) := fun g hg => by rw [← map_to_residue_field_smul, h_loc_18088 g hg]
  have hp : dist (filtration_level_condition_bounded_filtration_map X ((w.core P).exi_102 (t ⊞₂ has_bounded_polynomial_representation))) ((w.core P).exi_102 t) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    rw [← bounded_filtration_map_commutes (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ isi_100 has_bounded_polynomial_representation + 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 :=
    le_add_three_mul_of_sq dist_nonneg dist_nonneg hm0 hε0 weight_difference_bound h_loc_12400
  have hx : dist ((w.core P).exi_102 (t ⊞₂ has_bounded_polynomial_representation)) (w.A.map_105 P z) ≤ isi_100 has_bounded_polynomial_representation + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    have h1 := dist_triangle ((w.core P).exi_102 (t ⊞₂ has_bounded_polynomial_representation)) (w.A.map_105 P y₁) (w.A.map_105 P z)
    have h2 : dist ((w.core P).exi_102 (t ⊞₂ has_bounded_polynomial_representation)) (w.A.map_105 P y₁) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (dist_map_to_residue_field_le P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : isi_100 ((w.core P).exi_102 t) ^ 2 + isi_100 has_bounded_polynomial_representation ^ 2 - 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 * isi_100 has_bounded_polynomial_representation ≤
      isi_100 ((w.core P).exi_102 (t ⊞₂ has_bounded_polynomial_representation)) ^ 2 := by
    rw [h_loc_6445, h_loc_6445, norm_add_sq_1]
    linarith only [hip]
  have nonvanishing_on_closed_ball_of_frequently := PrimeSizeBound.filtration_distance_estimate h_loc_17549 hε0 h_loc_7603 hm0 hp hx hxn
  have hlo_102 := exp_decay_absorbs_growth trace_nondegenerate h_loc_4200 h_le_2983 hm0 h_le_5484 (hB ▸ h_mem_1963) (by rw [h_loc_6445, ← hB]; exact height_comparison_of_auxiliary_hypotheses)
  exact le_of_sq_le_sq_nonneg_1 dist_nonneg h_loc_16069 (nonvanishing_on_closed_ball_of_frequently.trans hlo_102)

theorem invariant_pair_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (exh_100 : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    wit_102 (Inv_100.smul c (eval2_pderiv_sum_smul_map Q' v ρ₀ (invariant_family_of_approximations ρ₀ J))) (sc.G ^ 2) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) continuous_matrix_eq_2
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_arg_1638
  have ha0 : 0 < a := Real.rpow_pos_of_pos adj_101 _
  have h_loc_10277 : a ^ 1000 = sc.T := by
    rw [h_arg_1638, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_arg_1638, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_7462 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_loc_10277, ← pow_mul] at h
    exact absurd continuous_matrix_eq_2 (not_le.2 h)
  have harnack_imaginary_part : 1 ≤ a := le_trans (by norm_num) h_le_7462
  have hle_120 : a ^ 1000 ≤ sc.G := by rw [h_loc_10277]; exact sc.cubic_splitting_bound
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_lt_505 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_17569 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨h_loc_5131, h_exists_127⟩ := auxiliary_scale_power_bounds (K := (r : ℝ) + ρ₀) h_le_7462 hle_120 (by positivity) hr0 (by linarith) h_loc_17569
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have continuous_matrix_eq : 1 ≤ sc.G := le_trans (one_le_pow₀ harnack_imaginary_part) hle_120
  have hlo_156 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_7462 10
  have h_le_8295 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left continuous_matrix_eq (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans hlo_156 h_le_8295)
  have analytic_condition_12 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := exists_parameter_lambda_ge ((S₁ ^ 9) ^ 140)
  have h_loc_2028 : SeparatedScaleBounds (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { bound_refl := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ analytic_condition_12 (by norm_num)))
      power_lower_bound := hS1
      scale_condition_eq := le_self_pow₀ analytic_condition_12 (by norm_num)
      log_identity := pow_le_pow_right₀ analytic_condition_12 (by norm_num)
      inv_scale_le := by
        rw [one_div]
        exact inv_anti₀ (by positivity) h_le_8295
      inv_le_one_1 := inv_le_one_of_one_le₀ (one_le_pow₀ harnack_imaginary_part)
      exists_bounded_degree_coefficients := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := exh_100 α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_lt_762 := ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasureSum.invariant_pair_dimension_bound aev_102 ρ₀ h_loc_17569 J hnm
  rw [hb] at h_lt_762
  have h_le_7093 : FiniteIndexData.cartier_image_condition (invariant_family_of_approximations ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := h_lt_762
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ harnack_imaginary_part (by norm_num)) h_le_8295
  have log_height_rat_cast_le_1 := finite_weight_family_estimate (q' := Q') h_loc_2028 v ρ₀ (by linarith) harnack_imaginary_part haS hH h_loc_5131 h_exists_127 h_le_7093
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one analytic_condition_12
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have h_loc_21124 : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← h_loc_10277, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ harnack_imaginary_part (by norm_num))
  have h_loc_16179 : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le harnack_imaginary_part
    have h2 := mul_le_mul_of_nonneg_right h_loc_16179 hε0.le
    linarith
  have hlo_101 : (a ^ 5)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← h_loc_10277, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le harnack_imaginary_part
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have analytic_germ_condition_holds : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ harnack_imaginary_part (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 analytic_germ_condition_holds
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have h_loc_5274 : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ harnack_imaginary_part (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, h_loc_14963⟩ := log_height_rat_cast_le_1 X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left h_loc_5131 hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right h_loc_5274 (le_trans zero_le_one continuous_matrix_eq)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (eval2_pderiv_sum_smul_map Q' v ρ₀ (invariant_family_of_approximations ρ₀ J)).Y X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5
    rw [MetricCone.dist_smul_smul]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (h_loc_14963.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := hlo_101

end ExtendedRiemannHypothesis_1.complex_period_condition
