module
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvariantPairEstimate_M07945
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueLimits

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem profile_comparison_smul (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    profile_comparison n (c • a) (d • b) = (c : ℝ) * d * profile_comparison n a b := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem smul_concatenate_intervals (c : ℝ≥0) (P : RootEnumerationCertificate) (h η : ℝ) : (c • P).concatenate_intervals h η = c • P.concatenate_intervals h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [RootEnumerationCertificate.concatenate_intervals, hμ]

theorem dist_smul_invariant_family {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.abs_sq_sub_profile_le w hX
  have h2 := J'.abs_sq_sub_profile_le w hX
  have h3 := J.pairing_sub_profile_bound w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_loc_1940 : 0 ≤ E := by
    have := sc.ramification_index_pos
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    positivity
  have hG : (c : ℝ) ^ 2 * profile_comparison sc.n a a + (d : ℝ) ^ 2 * profile_comparison sc.n b b -
      2 * (c * d * profile_comparison sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * profile_comparison sc.n a a = profile_comparison sc.n (c • a) (c • a) := by
      rw [profile_comparison_smul]; ring
    have e2 : (d : ℝ) ^ 2 * profile_comparison sc.n b b = profile_comparison sc.n (d • b) (d • b) := by
      rw [profile_comparison_smul]; ring
    have spe_100 : (c : ℝ) * d * profile_comparison sc.n a b = profile_comparison sc.n (c • a) (d • b) := by
      rw [profile_comparison_smul]
    rw [e1, e2, spe_100, hcd]
    ring
  have has_deriv_at_linear_mul_difference : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * isi_100 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * isi_100 (J'.Y X) ^ 2 - 2 * (c * d * matrix_family_bilinear_form (J.Y X) (J'.Y X)) := by
    have hip : matrix_family_bilinear_form (c • J.Y X) (d • J'.Y X) = c * d * matrix_family_bilinear_form (J.Y X) (J'.Y X) := by
      rw [bilinear_form_smul_invariant]
    rw [← hip]
    unfold matrix_family_bilinear_form
    rw [gauss_valuation_smul, gauss_valuation_smul]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_mem_2364 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_loc_1940, has_deriv_at_linear_mul_difference]
    have shifted_commutator_sandwich_eq_zero : (c : ℝ) ^ 2 * isi_100 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (profile_comparison sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have mul_106 : (d : ℝ) ^ 2 * isi_100 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (profile_comparison sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (c : ℝ) * d * (profile_comparison sc.n a b - E) ≤ c * d * matrix_family_bilinear_form (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 has_matrix_derivative_at_ratio)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 has_matrix_derivative_at_ratio) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem scale_root_certificate_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem scale_root_certificate_eq_zero_of_le {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem certificate_index_bounds {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < integer_threshold η := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 at h
  unfold integer_threshold
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem scale_root_estimate {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) {P : RootEnumerationCertificate} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (h_loc_19363 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k) :
    (c • P).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.one_le_rank
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := h_loc_19363 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' h_loc_15441 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k h_loc_15441
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (scale_root_certificate_le_one r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (scale_root_certificate_eq_zero_of_le hN.one_le_rank η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine certificate_index_bounds (r := r) hN.inv_sq_pos hN.initial_index_nonpos i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueLimits
