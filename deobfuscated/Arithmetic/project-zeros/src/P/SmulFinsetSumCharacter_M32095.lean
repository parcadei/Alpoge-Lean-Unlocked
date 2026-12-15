module

public import P.SiegelScaleBounds_M04396
public import P.DivScaleLeError_M64267
public import P.SiegelUniformizationFstOfProd_M67785
public import P.FiltrationEstimateOfIndep_M23301

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

section Box

theorem smul_foldr_eq_foldr_map_smul (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, smul_metric_cone_box, ih]

theorem smul_finset_sum_character {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun α => c • u α := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [smul_foldr_eq_foldr_map_smul, List.map_map]
  rfl

theorem dist_fold_le_sum_error {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [dist_translate_scaled_sum (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem bounded_family_comparison {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ s.card * d := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.length_toList]
  exact dist_fold_le_sum_error _ u v hd

end Box

section FiniteFamilies_3

theorem profile_comparison_smul_left (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    profile_comparison n (c • a) b = c * profile_comparison n a b := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem profile_comparison_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : profile_comparison n a b = profile_comparison n b a := by
  unfold profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem profile_comparison_smul_right (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    profile_comparison n a (c • b) = c * profile_comparison n a b := by
  rw [profile_comparison_comm, profile_comparison_smul_left, profile_comparison_comm]

theorem integrable_of_bounded_support {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast harnack_imaginary_part m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem profile_comparison_add_left (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    profile_comparison n (a + a') b = profile_comparison n a b + profile_comparison n a' b := by
  unfold profile_comparison
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end FiniteFamilies_3

section NormalizedMomentBounds

variable {sc : RationalUltrascale}

theorem dist_smul_invariant_family {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.InvariantPairApproximation sc q a)
    (J' : w.InvariantPairApproximation sc q (c • a)) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hX)
  have h2 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J' hX)
  have h3 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound w J J' hX)
  rw [profile_comparison_smul_left, profile_comparison_smul_right] at h2
  rw [profile_comparison_smul_right] at h3
  have he : 0 < sc.e := sc.ramification_index_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, mul_pow, mul_pow, mul_pow, hs]
  set G := profile_comparison sc.n a a
  set n1 := isi_100 (J.Y X) ^ 2
  set power_growth_estimate_of_le_pow := isi_100 (J'.Y X) ^ 2
  set i := matrix_family_bilinear_form (J.Y X) (J'.Y X)
  have shifted_commutator_sandwich_eq_zero : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h2.2]

theorem profile_comparison_add_right (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    profile_comparison n a (b + b') = profile_comparison n a b + profile_comparison n a b' := by
  rw [profile_comparison_comm, profile_comparison_add_left n b b' a hb hb', profile_comparison_comm n b a, profile_comparison_comm n b' a]

theorem dist_sum_pair_approximation_le {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (MatrixParameterBounds : w.InvariantPairApproximation sc q a) (SiegelAnalyticHypotheses : w.InvariantPairApproximation sc q b)
    (J : w.InvariantPairApproximation sc q (a + b)) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (MatrixParameterBounds.Y X ⊞₂ SiegelAnalyticHypotheses.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_of_bounded_support (a := a) (b := c) MatrixParameterBounds.concatenate_intervals.1 hc MatrixParameterBounds.le_one hc1 MatrixParameterBounds.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_of_bounded_support (a := b) (b := c) SiegelAnalyticHypotheses.concatenate_intervals.1 hc SiegelAnalyticHypotheses.le_one hc1 SiegelAnalyticHypotheses.supp
  have rational_valuation_condition_holds : profile_comparison sc.n (a + b) (a + b) =
      profile_comparison sc.n a a + profile_comparison sc.n a b + (profile_comparison sc.n b a + profile_comparison sc.n b b) := by
    rw [profile_comparison_add_left _ _ _ _ (ia _ J.concatenate_intervals.1 J.le_one) (ib _ J.concatenate_intervals.1 J.le_one),
      profile_comparison_add_right _ _ _ _ (ia _ MatrixParameterBounds.concatenate_intervals.1 MatrixParameterBounds.le_one) (ib _ MatrixParameterBounds.concatenate_intervals.1 MatrixParameterBounds.le_one),
      profile_comparison_add_right _ _ _ _ (ia _ SiegelAnalyticHypotheses.concatenate_intervals.1 SiegelAnalyticHypotheses.le_one) (ib _ SiegelAnalyticHypotheses.concatenate_intervals.1 SiegelAnalyticHypotheses.le_one)]
  have h_loc_12819 : profile_comparison sc.n (a + b) a = profile_comparison sc.n a a + profile_comparison sc.n b a :=
    profile_comparison_add_left _ _ _ _ (ia _ MatrixParameterBounds.concatenate_intervals.1 MatrixParameterBounds.le_one) (ib _ MatrixParameterBounds.concatenate_intervals.1 MatrixParameterBounds.le_one)
  have h_loc_18051 : profile_comparison sc.n (a + b) b = profile_comparison sc.n a b + profile_comparison sc.n b b :=
    profile_comparison_add_left _ _ _ _ (ia _ SiegelAnalyticHypotheses.concatenate_intervals.1 SiegelAnalyticHypotheses.le_one) (ib _ SiegelAnalyticHypotheses.concatenate_intervals.1 SiegelAnalyticHypotheses.le_one)
  have core_data_1 := profile_comparison_comm sc.n a b
  have n1 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w MatrixParameterBounds hX)
  have power_growth_estimate_of_le_pow := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w SiegelAnalyticHypotheses hX)
  have polynomial_bound_by_sixth_power := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hX)
  have one_le_secondary_scale := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound w MatrixParameterBounds SiegelAnalyticHypotheses hX)
  have h_loc_14449 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound w J MatrixParameterBounds hX)
  have h_loc_22672 := abs_le.1 (FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound w J SiegelAnalyticHypotheses hX)
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (J.Y X) (MatrixParameterBounds.Y X) (SiegelAnalyticHypotheses.Y X)
  have he : 0 < sc.e := sc.ramification_index_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, matrix_family_pairing_comm (MatrixParameterBounds.Y X ⊞₂ SiegelAnalyticHypotheses.Y X), mul_pow, hs]
  linarith [n1.2, power_growth_estimate_of_le_pow.2, polynomial_bound_by_sixth_power.2, one_le_secondary_scale.2, h_loc_14449.1, h_loc_22672.1]

theorem scaled_sqrt_error_le (hT : modular_divisibility_data_condition_1 sc) {n : ℝ} (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ neg_mul_error_bound sc 1 * √n := by
  have pol_110 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_le_4595 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_8048 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg h_loc_18580.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have continuous_matrix_eq_2 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_2983 : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left continuous_matrix_eq_2 he.le).trans h_le_8048
  have hlo_102 : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt form_nonneg_of_mem, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right h_le_4595 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left pol_110 (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hlo_102
  have hlo_101 := ModularDensity.div_scale_le_error hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt form_nonneg_of_mem
    _ ≤ √n * neg_mul_error_bound sc 1 := mul_le_mul_of_nonneg_left (hle.trans hlo_101) hsn
    _ = neg_mul_error_bound sc 1 * √n := mul_comm _ _

end NormalizedMomentBounds

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_11
