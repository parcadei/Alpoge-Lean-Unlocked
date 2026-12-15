import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ConjugateDualListCriterion_M10385
import P.HyperbolicBoundNonneg_M82906
import P.ContinuousComplexCoordinateFunction_M43610
import P.HyperbolicBoundNonneg_M10414

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma vector_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_sqrt_energy (v : Space_1 N) : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma radical_certificate_zero : exists_bounded_radical_certificate (0 : Space_1 N) = 0 := by simp [exists_bounded_radical_certificate]

private lemma lattice_weight_sum_nonneg (X : ℂ → Space_1 N) : 0 ≤ lattice_weight_sum X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (vector_bound_nonneg _) (vector_bound_nonneg _)

private lemma fiber_integral_smul (hG : PrimeFamilyEstimates) {y : Space_1 N} (hy : y ≠ 0) (V : Space_1 N) {c : ℂ} (hc : c ≠ 0) :
    measurable_fiber_integral_sum (c • y) (c • V) = measurable_fiber_integral_sum y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_const_smul_on_ball {X : ℂ → Space_1 N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section ConeMatrixWitness
variable (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ)

private lemma bounded_lattice_smul (hP : analytic_derivative_condition_3) {x : Space_1 N} {X : ℂ → Space_1 N} (hX : C.BoundedAdjointLattice x X)
    {c : ℂ} (hc : c ≠ 0) : C.BoundedAdjointLattice x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have eva_108 : exists_bounded_radical_certificate (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have nor_101 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_on_ball hd c hz, quadratic_value_smul_eq_sq_mul]
  field_simp

private lemma lattice_weight_smul {X : ℂ → Space_1 N} (hX : C.toPair.local_series_growth X) {c : ℂ} (hc : c ≠ 0) :
    lattice_weight_sum (fun z => c • X z) = lattice_weight_sum X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have eva_108 : exists_bounded_radical_certificate (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have nor_101 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_on_ball hX.1 c hz, quadratic_value_smul_eq_sq_mul]
  field_simp

private lemma complex_curve_bound_smul (hF : DifferentialExactnessHypotheses) (hφ : field_point_condition φ) {X : ℂ → Space_1 N} (hX : C.toPair.local_series_growth X)
    {c : ℂ} (hc : c ≠ 0) : C.complex_curve_bound δ φ (fun z => c • X z) = C.complex_curve_bound δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_const_smul_on_ball hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma weighted_bound_smul (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) (hφ : field_point_condition φ) (ε : ℝ) {X : ℂ → Space_1 N}
    (hX : C.toPair.local_series_growth X) {c : ℂ} (hc : c ≠ 0) : C.local_exponent_sum_sub_correction δ φ ε (fun z => c • X z) = C.local_exponent_sum_sub_correction δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [ConeMatrixWitness.local_exponent_sum_sub_correction, complex_curve_bound_smul C δ φ hF hφ hX hc, lattice_weight_smul C hX hc, deriv_const_smul_on_ball hX.1 c h0,
    fiber_integral_smul hG (hX.2 0 h0).1.1 _ hc]

private lemma bounded_lattice_const {x : Space_1 N} (hx : x ∈ C.paired_bounds_of_parity_reduction) : C.BoundedAdjointLattice x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [exists_bounded_radical_certificate]⟩

private lemma weighted_bound_const_1 (hF : DifferentialExactnessHypotheses) (hφ : field_point_condition φ) (ε : ℝ) {x : Space_1 N} (hx : x ∈ C.homogeneous_system_of_integral_extension) :
    C.local_exponent_sum_sub_correction δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have complex_function_pairing : C.gram_form_eq_quadratic_of_sum δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [exists_hermitian_quadratic_potential]
  simp [ConeMatrixWitness.local_exponent_sum_sub_correction, ConeMatrixWitness.complex_curve_bound, lattice_weight_sum, measurable_fiber_integral_sum, exists_bounded_radical_certificate, complex_function_pairing]

private lemma fiber_integral_le_of_bounded_lattice (hG : PrimeFamilyEstimates) (hP : analytic_derivative_condition_3) {x : Space_1 N} {D : ℝ} (h_loc_16078 : C.toPair.analytic_growth_at_point x D)
    {X : ℂ → Space_1 N} (hX : C.BoundedAdjointLattice x X) : measurable_fiber_integral_sum (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_loc_24386 : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h_loc_24386 hc
  have hdisc : C.toPair.local_series_growth fun z => c⁻¹ • X z := (bounded_lattice_smul C hP hX (inv_ne_zero hc0)).1
  have h := h_loc_16078 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_const_smul_on_ball hd.1 _ h0] at h
  have he : measurable_fiber_integral_sum (X 0) (deriv X 0) = measurable_fiber_integral_sum x (c⁻¹ • deriv X 0) := by
    rw [← fiber_integral_smul hG h_loc_24386 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end ConeMatrixWitness

section ConeMatrixWitness
variable (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ)

private lemma height_bound_of_local_bounds (hG : PrimeFamilyEstimates) (hP : analytic_derivative_condition_3) {x : Space_1 N} {D A ε : ℝ} (h_loc_16078 : C.toPair.analytic_growth_at_point x D)
    (hA : ∀ X, C.BoundedAdjointLattice x X → -A ≤ C.complex_curve_bound δ φ X) {X : ℂ → Space_1 N} (hX : C.BoundedAdjointLattice x X) :
    C.local_exponent_sum_sub_correction δ φ ε X ≤ D + A - ε * lattice_weight_sum X := by
  have h1 := fiber_integral_le_of_bounded_lattice C hG hP h_loc_16078 hX
  have h2 := hA X hX
  simp only [ConeMatrixWitness.local_exponent_sum_sub_correction]
  linarith

private lemma lower_bound_of_analytic_growth (hH : analytic_map_measure_condition) (hG : PrimeFamilyEstimates) (hP : analytic_derivative_condition_3) (hF : DifferentialExactnessHypotheses)
    (hE : analytic_differential_condition_4) (hD : curve_bound_dilation_estimate) (h_loc_19585 : analytic_regularity_condition_8) (hφ : field_point_condition φ) {x : Space_1 N} {D A : ℝ} (hx : x ∈ C.paired_bounds_of_parity_reduction)
    (h_loc_16078 : C.toPair.analytic_growth_at_point x D) (hA : ∀ X, C.BoundedAdjointLattice x X → -A ≤ C.complex_curve_bound δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.analytic_curve_approximation δ φ ε x X := by
  set S := {g | ∃ X, C.BoundedAdjointLattice x X ∧ C.local_exponent_sum_sub_correction δ φ ε X = g} with hS
  have eva_108 : S.Nonempty := ⟨_, fun _ => x, bounded_lattice_const C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := height_bound_of_local_bounds C δ φ (ε := ε) hG hP h_loc_16078 hA hX
    nlinarith [lattice_weight_sum_nonneg X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.BoundedAdjointLattice x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.local_exponent_sum_sub_correction δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup eva_108 (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, bounded_lattice_smul C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [weighted_bound_smul C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X h_loc_2332 h_loc_24386 h_loc_9987 using hseq
  set L := (D + A - M + 1) / ε with hL
  have h_loc_24591 : ∀ k, lattice_weight_sum (X k) ≤ L := by
    intro k
    have h1 := height_bound_of_local_bounds C δ φ (ε := ε) hG hP h_loc_16078 hA (h_loc_2332 k)
    have h2 := h_loc_9987 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < exists_bounded_radical_certificate x := by
    rcases (vector_bound_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have noe_100 : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * exists_bounded_radical_certificate x ≤ exists_bounded_radical_certificate (X k z) ∧ exists_bounded_radical_certificate (X k z) ≤ Real.exp κ * exists_bounded_radical_certificate x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := ComplexDerivativeIntegral.lattice_weight_sum_of_deriv_bound (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (h_loc_2332 k).1.1 (fun z hz => ((h_loc_2332 k).1.2 z hz).1.1) (h_loc_2332 k).2.2 (h_loc_24591 k) z hz
    rwa [h_loc_24386 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := noe_100 r hr
    exact ⟨Real.sqrt (Real.exp κ * exists_bounded_radical_certificate x), fun k z hz =>
      (norm_le_sqrt_energy _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, h_le_8416, hconv⟩ :=
    DifferentiableLimits.montel_subsequence_on_ball hH X (fun k => (h_loc_2332 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_ne_zero_726 : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz h_arg_14480
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := noe_100 ‖z‖ (by simpa using hz)
    have h_loc_16538 : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by unfold exists_bounded_radical_certificate; fun_prop
    have hei_109 : Real.exp (-κ) * exists_bounded_radical_certificate x ≤ exists_bounded_radical_certificate (Y z) :=
      ge_of_tendsto ((h_loc_16538.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [h_arg_14480, radical_certificate_zero] at hei_109
    have : 0 < Real.exp (-κ) * exists_bounded_radical_certificate x := by positivity
    linarith
  have h_mem_1528 : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [h_loc_24386] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have h_loc_9119 : C.toPair.local_series_growth Y :=
    h_loc_19585 N n C.toPair (fun k => X (σ k)) Y (fun k => (h_loc_2332 (σ k)).1) hconv h_ne_zero_726 (h_mem_1528 ▸ hx)
  obtain ⟨h_loc_20638, h_exists_106⟩ := ContinuousLogWeights.bounded_lattice_sequence_at_origin hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => h_loc_2332 (σ k)) (fun k => h_loc_24386 (σ k)) (fun k => h_loc_24591 (σ k)) Y h_loc_9119 hconv
  have h_le_7617 : M ≤ C.local_exponent_sum_sub_correction δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, h_le_8571⟩ := ((h_exists_106 (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := h_loc_9987 (σ k)
    have h_loc_13929 : (K : ℝ) ≤ σ k := by exact_mod_cast h_le_8571.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, h_loc_20638, fun Z int_109 => (le_csSup hbdd ⟨Z, int_109, rfl⟩).trans h_le_7617⟩

end ConeMatrixWitness

theorem finite_reduction_condition_holds : finite_reduction_condition := by
  intro hH hG _ hE hP hF hD hT h_loc_19585 N n C δ φ x D hφ hx h_loc_16078 h_loc_12512 η hη
  obtain ⟨A, hA⟩ :=
    AnalyticGradient.complex_curve_bound_lower hG hP hF hD hT C δ φ hφ x h_loc_12512
  have ring_hom_ext_of_surjective_mod : ∀ ε : ℝ, 0 < ε → ∃ X, C.analytic_curve_approximation δ φ ε x X := fun ε hε =>
    lower_bound_of_analytic_growth C δ φ hH hG hP hF hE hD h_loc_19585 hφ hx h_loc_16078 hA hε
  choose! h_loc_5076 hXe using ring_hom_ext_of_surjective_mod
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with h_arg_13085
  have he : ∀ k, 0 < e k := fun k => by positivity
  have h_loc_13708 : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [h_arg_13085, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.local_exponent_sum_sub_correction δ φ (e k) (h_loc_5076 (e k)) with h_arg_1638
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (bounded_lattice_const C hx)
    rwa [weighted_bound_const_1 C δ φ hF hφ _ hx.1] at this
  have h_le_1732 : ∀ k, a k ≤ D + A := fun k => by
    have := height_bound_of_local_bounds C δ φ (ε := e k) hG hP h_loc_16078 hA (hXe (e k) (he k)).1
    nlinarith [lattice_weight_sum_nonneg (h_loc_5076 (e k)), he k]
  have exists_square_parameter_configuration : ∀ k, a k + e k / 2 * lattice_weight_sum (h_loc_5076 (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [h_arg_1638, ConeMatrixWitness.local_exponent_sum_sub_correction, h_loc_13708] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have h_le_7551 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [h_le_7551 m, h_le_1732 m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have h_le_7055 : e k ≤ η / 2 := by
    simp only [h_arg_13085]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, h_loc_5076 (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := exists_square_parameter_configuration k
    nlinarith
  · have h1 := fiber_integral_le_of_bounded_lattice C hG hP h_loc_16078 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (lattice_weight_sum_nonneg (h_loc_5076 (e k)))
    simp only [h_arg_1638, ConeMatrixWitness.local_exponent_sum_sub_correction] at h2
    linarith

end w_arith.Hyperbolic_1.Log_1
