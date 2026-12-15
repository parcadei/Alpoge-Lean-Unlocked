import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma vector_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma growth_bound_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : analytic_growth_bound T f) (hT : T ≤ T') : analytic_growth_bound T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

private lemma analytic_family_mono (C : Pair N n) {T T' : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (h : C.complex_coordinate_family_condition_1 T X c L) (hT : T ≤ T') : C.complex_coordinate_family_condition_1 T' X c L :=
  ⟨h.1, growth_bound_mono h.2.1 hT, growth_bound_mono h.2.2.1 hT, growth_bound_mono h.2.2.2 hT⟩

private lemma analytic_frame_mono (C : Cone N n) {T T' : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (h : C.analytic_frame_condition T X B L) (hT : T ≤ T') : C.analytic_frame_condition T' X B L :=
  ⟨h.1, growth_bound_mono h.2.1 hT, growth_bound_mono h.2.2.1 hT, growth_bound_mono h.2.2.2 hT⟩

private lemma deriv_eq_of_eq_on_ball {f g : ℂ → Space_1 N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma lattice_weight_sum_congr {f g : ℂ → Space_1 N} (h : EqOn f g (ball 0 1)) : lattice_weight_sum f = lattice_weight_sum g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eq_on_ball h hz, h hz]

private lemma complex_curve_bound_congr (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) {f g : ℂ → Space_1 N}
    (h : EqOn f g (ball 0 1)) : C.complex_curve_bound δ φ f = C.complex_curve_bound δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eq_on_ball h hz, h hz]

private lemma weighted_lower_bound_congr (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (ε : ℝ) {f g : ℂ → Space_1 N}
    (h : EqOn f g (ball 0 1)) : C.local_exponent_sum_sub_correction δ φ ε f = C.local_exponent_sum_sub_correction δ φ ε g := by
  unfold ConeMatrixWitness.local_exponent_sum_sub_correction
  rw [h (mem_ball_self one_pos), deriv_eq_of_eq_on_ball h (mem_ball_self one_pos),
    complex_curve_bound_congr C δ φ h, lattice_weight_sum_congr h]

private lemma bounded_adjoint_lattice_congr (C : ConeMatrixWitness N n) {x : Space_1 N} {f g : ℂ → Space_1 N}
    (h : EqOn f g (ball 0 1)) (hf : C.BoundedAdjointLattice x f) : C.BoundedAdjointLattice x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_of_eq_on_ball h hz, h hz]

private lemma fiber_integral_sum_smul (y V : Space_1 N) (c : ℂ) : measurable_fiber_integral_sum y (c • V) = ‖c‖ ^ 2 * measurable_fiber_integral_sum y V := by
  have h1 : exists_bounded_radical_certificate (c • V) = ‖c‖ ^ 2 * exists_bounded_radical_certificate V := by
    simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [measurable_fiber_integral_sum, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma log_derivative_le_lattice_weight_sum {X : ℂ → Space_1 N}
    (hi : IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) ≤ lattice_weight_sum X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (vector_bound_nonneg _) (vector_bound_nonneg _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma lattice_weight_sum_nonneg (X : ℂ → Space_1 N) : 0 ≤ lattice_weight_sum X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (vector_bound_nonneg _) (vector_bound_nonneg _)

private lemma exists_radius_with_small_error (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem auxiliary_condition_holds_3 : auxiliary_condition_20 := by
  intro _ h_loc_19247 h_arg_8223 h_loc_14658 h_arg_3723 h_loc_1609 h_loc_3106 N n C δ φ x D v hδ hsup hx hD hL hV
  have hinv : field_point_condition φ := hsup.1
  obtain ⟨A, hA⟩ := h_loc_3106 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := h_arg_8223 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, h_arg_5273, hex_100, hchar⟩ :=
    h_arg_3723 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, h_arg_5948, hYX, h_mem_2190⟩ := h_loc_1609 N n C δ φ x ε X hinv hε h_arg_5273
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have h_loc_10470 : C.BoundedAdjointLattice x Y := bounded_adjoint_lattice_congr C hXY h_arg_5273.1
  have h_loc_17103 : lattice_weight_sum Y = lattice_weight_sum X := (lattice_weight_sum_congr hXY).symm
  have h_loc_13304 : C.complex_curve_bound δ φ Y = C.complex_curve_bound δ φ X := (complex_curve_bound_congr C δ φ hXY).symm
  have h_loc_23661 : C.local_exponent_sum_sub_correction δ φ ε Y = C.local_exponent_sum_sub_correction δ φ ε X := (weighted_lower_bound_congr C δ φ ε hXY).symm
  obtain ⟨T₁, hT₁⟩ := h_loc_14658 N n C.toPair Y h_arg_5948 h_mem_2190
  obtain ⟨T₂, hT₂⟩ := h_loc_19247 N n C.toPair.toCone Y h_arg_5948 h_mem_2190
  obtain ⟨θ, hθ, h_loc_10794⟩ := hA (max T₁ T₂) ε hε (η / 3) hη₁
  obtain ⟨r, hr, h_loc_18716⟩ :=
    exists_radius_with_small_error |measurable_fiber_integral_sum (Y 0) (deriv Y 0)| (|b| * lattice_weight_sum Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨c, L, extension_size_le⟩ := hT₁ r hr
  obtain ⟨B, M, h_le_2943⟩ := hT₂ r hr
  have h_loc_3004 := analytic_family_mono C.toPair extension_size_le (le_max_left T₁ T₂)
  have h_loc_12215 := analytic_frame_mono C.toPair.toCone h_le_2943 (le_max_right T₁ T₂)
  obtain ⟨hadm, h_loc_17643, h_loc_23220⟩ := hb x Y h_loc_10470 r hr
  have h_loc_1940 : 0 ≤ lattice_weight_sum Y := lattice_weight_sum_nonneg Y
  have h_loc_23715 : lattice_weight_sum (fun z => Y (r * z)) ≤ lattice_weight_sum Y := by
    rw [h_loc_17643]
    exact log_derivative_le_lattice_weight_sum h_loc_10470.2.2 hr.2.le
  have h_le_653 : 0 ≤ lattice_weight_sum (fun z => Y (r * z)) := lattice_weight_sum_nonneg _
  have exh_100 : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.complex_curve_bound δ φ Y - C.complex_curve_bound δ φ (fun z => Y (r * z))| ≤
      |b| * lattice_weight_sum Y * (-Real.log r) :=
    h_loc_23220.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) h_loc_1940) exh_100)
  have has_deriv_at_radial_eval : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have rea_104 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.local_exponent_sum_sub_correction δ φ ε (fun z => Y (r * z)) = r ^ 2 * measurable_fiber_integral_sum (Y 0) (deriv Y 0) -
      C.complex_curve_bound δ φ (fun z => Y (r * z)) - ε * lattice_weight_sum (fun z => Y (r * z)) := by
    simp only [ConeMatrixWitness.local_exponent_sum_sub_correction, has_deriv_at_radial_eval, fiber_integral_sum_smul, rea_104, mul_zero]
  have h_loc_2516 : C.local_exponent_sum_sub_correction δ φ ε Y = measurable_fiber_integral_sum (Y 0) (deriv Y 0) - C.complex_curve_bound δ φ Y - ε * lattice_weight_sum Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (measurable_fiber_integral_sum (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (measurable_fiber_integral_sum (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.complex_curve_bound δ φ Y - C.complex_curve_bound δ φ (fun z => Y (r * z)))
  have nor_101 := le_abs_self (C.complex_curve_bound δ φ Y - C.complex_curve_bound δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left h_loc_23715 hε.le
  have hm1 := min_le_left θ (η / 3)
  have par_101 := min_le_right θ (η / 3)
  have h_loc_16184 := mul_nonneg (mul_nonneg (abs_nonneg b) h_loc_1940) exh_100
  have h_loc_19040 : ∀ Z, C.BoundedAdjointLattice x Z → C.local_exponent_sum_sub_correction δ φ ε Z ≤ C.local_exponent_sum_sub_correction δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z int_109
    have := h_arg_5273.2 Z int_109
    linarith
  have intermediate_field_valuation_condition_holds_3 := h_loc_10794 x (fun z => Y (r * z)) c L B M v h_loc_3004 h_loc_12215 hadm hV h_loc_19040
  have hw : ε * (1 + lattice_weight_sum (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [h_loc_17103] at h_loc_23715
    nlinarith
  have hA1 : A * (ε * (1 + lattice_weight_sum (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + lattice_weight_sum (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have complex_derivative_eq : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hAε : A * ε * (1 + lattice_weight_sum (fun z => Y (r * z))) = A * (ε * (1 + lattice_weight_sum (fun z => Y (r * z)))) := by ring
  linarith

end w_arith.Hyperbolic_1.Log_1
