import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.DerivativeEstimateOnUnitBall_M42171

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma norm_sq_le_coordinate_bound (v : Space_1 N) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have h0 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have wed_100 : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) wed_100 2
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt h0

private lemma quadratic_sum_le_card_mul_norm_sq (v : Space_1 N) : exists_bounded_radical_certificate v ≤ N * ‖v‖ ^ 2 := by
  calc exists_bounded_radical_certificate v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma fiber_integral_smul (y V : Space_1 N) (c : ℂ) : measurable_fiber_integral_sum y (c • V) = ‖c‖ ^ 2 * measurable_fiber_integral_sum y V := by
  simp only [measurable_fiber_integral_sum, quadratic_value_smul_eq_sq_mul, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma exists_radial_integral_bound (hD : curve_bound_dilation_estimate) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} {x : Space_1 N} {ε : ℝ} {X : ℂ → Space_1 N} (hφ : field_point_condition φ) (hε : 0 < ε)
    (hX : C.analytic_curve_approximation δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      lattice_weight_sum X - ∫ z in ball (0 : ℂ) r, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := measurable_fiber_integral_sum (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * lattice_weight_sum X|) / ε, by positivity, fun r hr1 rea_104 => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, smo_100, hch⟩ := hb x X hX.1 r ⟨hr0, rea_104⟩
  have hg := hX.2 _ hadm
  have h_mem_828 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have has_deriv_at_radial_eval : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h_loc_24386 : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using h_mem_828.hasDerivAt
    exact (h_loc_24386.scomp (0 : ℂ) hh).deriv
  simp only [ConeMatrixWitness.local_exponent_sum_sub_correction, mul_zero, has_deriv_at_radial_eval, fiber_integral_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    smo_100] at hg
  rw [← hf] at hg
  have hle_124 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le rea_104.le)
  have exh_100 : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.complex_curve_bound δ φ (fun z => X (r * z)) - C.complex_curve_bound δ φ X ≤ b * lattice_weight_sum X * (-Real.log r) := by
    have := neg_abs_le (C.complex_curve_bound δ φ X - C.complex_curve_bound δ φ fun z => X (r * z))
    linarith
  have h4 : b * lattice_weight_sum X * (-Real.log r) ≤ |b * lattice_weight_sum X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) exh_100 hle_124 (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma exists_derivative_sq_bound (hE : analytic_differential_condition_4) (hD : curve_bound_dilation_estimate) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} {x : Space_1 N} {ε : ℝ} {X : ℂ → Space_1 N} (hφ : field_point_condition φ) (hε : 0 < ε)
    (hX : C.analytic_curve_approximation δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_radial_integral_bound hD hφ hε hX
  set e : ℂ → ℝ := fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) with he
  have h_loc_18443 : lattice_weight_sum X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have eva_108 : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (hyperbolic_bound_nonneg _) (hyperbolic_bound_nonneg _)
  obtain ⟨b', hb'⟩ := hE N (lattice_weight_sum X)
  have h_loc_15940 : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a harnack_imaginary_part polynomial_differentiation
    set s := (1 - ‖a‖) / 2 with h_arg_4937
    set r := (3 * ‖a‖ - 1) / 2 with h_arg_1849
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have h_loc_20309 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ lattice_weight_sum X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set h_loc_20309)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub h_loc_20309).eventuallyLE
      rw [h_loc_18443]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ lattice_weight_sum X := by
      rw [h_loc_18443]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have h_loc_9518 := hb' X a s hs (hd.mono hsub) (fun z hz => eva_108 z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have abv_100 : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have h_loc_9582 : 1 - r = 3 * s := by linarith
      rw [h_loc_9582] at abv_100
      linarith
    have h_loc_102 := le_of_mul_le_mul_left h7 hs
    have hlo_156 : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [h_arg_4937]; ring
    linarith
  have h_loc_9134 : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have h_subset_88 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := h_loc_9134.exists_bound_of_continuousOn (hdc.mono h_subset_88)
  obtain ⟨z0, h_loc_8439, stable_subspace_of_commuting_span⟩ := h_loc_9134.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono h_subset_88))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (eva_108 z0 (h_subset_88 h_loc_8439))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases harnack_imaginary_part : 2 / 3 ≤ ‖a‖
  · have h1 := h_loc_15940 a harnack_imaginary_part ha'
    have hpos : 0 < exists_bounded_radical_certificate (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (eva_108 a ha); positivity) (norm_sq_le_coordinate_bound _)
    have hq : exists_bounded_radical_certificate (deriv X a) = e a * exists_bounded_radical_certificate (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ exists_bounded_radical_certificate (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (norm_sq_le_coordinate_bound _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * exists_bounded_radical_certificate (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (quadratic_sum_le_card_mul_norm_sq _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have complex_structure_intertwine_map : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have h_loc_21159 := hD a complex_structure_intertwine_map
    have parabolic_automorphism_of_scale : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 stable_subspace_of_commuting_span a complex_structure_intertwine_map
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_loc_21159 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le parabolic_automorphism_of_scale 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem polynomial_relation_principle_holds : polynomial_relation_principle := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := exists_derivative_sq_bound hE hD hφ hε hX
  have hS : IsClosed {y : Space_1 N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, h_exists_169, hYX, h_mem_152, B, hB⟩ := w_arith.Hyperbolic_1.IntervalDerivatives.derivative_estimate_on_unit_ball hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have h_le_8416 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨h_exists_169, h_le_8416, ?_⟩, hYX, fun z hz => ⟨(h_mem_152 z hz).2, (h_mem_152 z hz).1⟩⟩
  have has_deriv_at_radial_eval : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((h_le_8416.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have h_loc_21766 : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < exists_bounded_radical_certificate (X z) := lt_of_lt_of_le (by positivity) (norm_sq_le_coordinate_bound (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [has_deriv_at_radial_eval hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ exists_bounded_radical_certificate (deriv X z) := norm_sq_le_coordinate_bound _
    _ = exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) * exists_bounded_radical_certificate (X z) := by field_simp
    _ ≤ exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((quadratic_sum_le_card_mul_norm_sq _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (hyperbolic_bound_nonneg _) hpos.le)
    _ = N * B ^ 2 * (exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) := mul_comm _ _

end w_arith.Hyperbolic_1.Log_1
