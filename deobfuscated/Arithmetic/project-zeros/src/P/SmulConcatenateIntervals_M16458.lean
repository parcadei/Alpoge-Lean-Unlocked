module
public import P.RootCertificateScaleSmul_M29124
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvariantPairEstimate_M07945
public import P.ExistsUniformWeightPowerBound_M38826
public import P.BoundedCoordinateFamilyEstimate_M20407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularMeasure_5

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

theorem finite_measure_scale_of_parameters : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {Q : ℕ} [NeZero Q],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    h_arg_10194 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∃ invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q ((root_certificate_of_scale h η β r k₀ x).concatenate_intervals h η),
        SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
          (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc Q _ hN hR hlo height_linear_forms_le J
  have invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q ((root_certificate_of_scale h η β r k₀ x).concatenate_intervals h η) := fun x =>
    Classical.choice ((hR.exists_uniform_prime_thresholds _ (affine_relation_system_threshold hN x)).1 Q hlo height_linear_forms_le)
  refine ⟨invariant_pair_approx, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (scale_threshold β r : ℝ≥0) with h_loc_19799
  set complex_of_rooted_direction_system : AdmissibleScale Φ β r → ℝ≥0 := fun x => ((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : siegel_uniformization_1 fun o (x : AdmissibleScale Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := joint_iff_marginals_and_independence.1 hX'
  have h_le_6454 : (Inv_100.smul ρ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [PrimeAverages.smul_finset_sum_character]
    rfl
  have h_le_5311 : (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx).Y X = prime_power_fiber_scaling_finset_sum Finset.univ fun x => complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x := rfl
  rw [h_le_6454, h_le_5311]
  have hfx : ∀ (x : AdmissibleScale Φ β r) (t : ℝ≥0) (y : w.A.M.F), bou_100 (fun o => X o x) y → y.mul_volume_ball_le_lintegral_of_circle_average = 0 →
      bou_100 (fun o => X o x) (t • y) ∧ (t • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun x t y hy hm =>
    ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul t _ hy, by rw [Mri_100.residue_weight_eq_succ, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := bounded_coordinate_family_estimate w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (complex_of_rooted_direction_system x) _ ((invariant_pair_approx x).fix _ (hu x)) ((invariant_pair_approx x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_1940 : 0 ≤ E := by have := sc.ramification_index_pos; positivity
  have h_lt_505 : (0 : ℝ) ≤ ρ := ρ.2
  have h_loc_20192 : ∀ x, (complex_of_rooted_direction_system x : ℝ) ≤ ρ := by
    intro x
    have hle : complex_of_rooted_direction_system x ≤ ρ := by
      rw [hcx, h_loc_19799]
      dsimp only
      unfold scale_threshold
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have h_loc_19636 : ∀ x, dist (ρ • (J x).Y fun o => X o x) (complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η = complex_of_rooted_direction_system x • (root_certificate_of_scale h η β r k₀ x).concatenate_intervals h η := by
      rw [← smul_concatenate_intervals, ← smul_concatenate_intervals, root_certificate_scale_smul hN x]
    refine (dist_smul_invariant_family (J x) (invariant_pair_approx x) ρ (complex_of_rooted_direction_system x) hrel (hu x)).trans ?_
    have := h_loc_20192 x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (AdmissibleScale Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (AdmissibleScale Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (h_loc_19636 x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have h_le_4664 : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he adj_101.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have h_le_329 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := h_le_4664
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have exc_101 : 0 < t := Real.rpow_pos_of_pos adj_101 _
  have height_affine_pair_le : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_14708 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt exc_101.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.exists_small_power_specialization.1
    linarith
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = t⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [ht, ← Real.rpow_neg adj_101.le]
    norm_num
  have h_le_4150 : 2 * Real.sqrt E ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    rw [hlo_101]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← height_affine_pair_le, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have first_period_eq : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by positivity
  have hfin : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun x => complex_of_rooted_direction_system x • (invariant_pair_approx x).Y fun o => X o x) ^ 2 ≤
      ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = scale_threshold β r := by simp [h_loc_19799]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ^ 2 =
        (Fintype.card (AdmissibleScale Φ β r) : ℝ) * ((ρ : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt first_period_eq, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk first_period_eq
  have hr0 : 0 ≤ (scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    have : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by rw [hlo_101]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularMeasure_5
