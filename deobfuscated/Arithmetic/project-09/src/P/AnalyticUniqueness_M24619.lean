import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.HyperbolicBoundNonneg_M17041

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

open DifferentialIntegration.uniqueness_hypothesis.QuadraticScaling

private def real_cutoff (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def indexed_monomial_value (a t : ℝ) : ℝ := 2 * real_cutoff (Real.log (a + 2 - t)⁻¹)

private def measure_bound_function (a K t : ℝ) : ℝ := K * real_cutoff ((a + 2 - t)⁻¹ - 1 / 2)

private lemma has_deriv_at_transition_primitive (x : ℝ) : HasDerivAt real_cutoff (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma smooth_transition_primitive : ContDiff ℝ ∞ real_cutoff := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (has_deriv_at_transition_primitive x).differentiableAt, ?_⟩
  have h : deriv real_cutoff = Real.smoothTransition := funext fun x => (has_deriv_at_transition_primitive x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma transition_primitive_eq_zero {x : ℝ} (hx : x ≤ 0) : real_cutoff x = 0 := by
  unfold real_cutoff
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma real_weight_nonneg (x : ℝ) : 0 ≤ real_cutoff x := by
  rcases le_total x 0 with hx | hx
  · rw [transition_primitive_eq_zero hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma smooth_cutoff_le_self {x : ℝ} (hx : 0 ≤ x) : real_cutoff x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold real_cutoff
  simpa using h

private lemma transition_mul_sub_le_primitive {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ real_cutoff x := by
  unfold real_cutoff
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma sub_one_le_smooth_cutoff (x : ℝ) : x - 1 ≤ real_cutoff x := by
  rcases le_total x 1 with hx | hx
  · linarith [real_weight_nonneg x]
  · have h := transition_mul_sub_le_primitive zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma has_deriv_at_inv_gap {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma has_deriv_at_log_inv_sub {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (has_deriv_at_inv_gap ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma has_deriv_at_smooth_weight {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (indexed_monomial_value a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((has_deriv_at_transition_primitive _).comp t (has_deriv_at_log_inv_sub ht)).const_mul 2

private lemma has_deriv_at_measure_bound {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (measure_bound_function a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((has_deriv_at_transition_primitive _).comp t ((has_deriv_at_inv_gap ht).sub_const (1 / 2))).const_mul K

private lemma smooth_at_indexed_monomial {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (indexed_monomial_value a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (smooth_transition_primitive.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma smooth_at_measure_bound {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (measure_bound_function a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (smooth_transition_primitive.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma weight_eq_zero_of_le_add_one {a t : ℝ} (ht : t ≤ a + 1) : indexed_monomial_value a t = 0 := by
  unfold indexed_monomial_value
  rw [transition_primitive_eq_zero, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma measure_bound_eq_zero_of_le {a K t : ℝ} (ht : t ≤ a) : measure_bound_function a K t = 0 := by
  unfold measure_bound_function
  rw [transition_primitive_eq_zero, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma weight_nonneg_1 (a t : ℝ) : 0 ≤ indexed_monomial_value a t :=
  mul_nonneg zero_le_two (real_weight_nonneg _)

private lemma inv_sq_le_exp_weight {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (indexed_monomial_value a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : indexed_monomial_value a t = 2 * real_cutoff (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := sub_one_le_smooth_cutoff (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + indexed_monomial_value a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (indexed_monomial_value a t) := Real.exp_add _ _

private lemma measure_weight_estimate {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * indexed_monomial_value a t ≤ measure_bound_function a K t ∧
    2 * deriv (indexed_monomial_value a) t ^ 2 * M ≤ deriv (measure_bound_function a K) t ∧
    0 ≤ deriv (measure_bound_function a K) t ∧ 0 ≤ deriv (deriv (measure_bound_function a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with h_arg_6372
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with h_arg_4416
  have h_loc_1410 := Real.smoothTransition.nonneg (u - 1 / 2)
  have h_loc_3577 := Real.smoothTransition.nonneg L
  have h_loc_20145 := Real.smoothTransition.le_one L
  have hχ' : deriv (measure_bound_function a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (has_deriv_at_measure_bound ht).deriv
  have hκ' : deriv (indexed_monomial_value a) t = 2 * (Real.smoothTransition L * u) :=
    (has_deriv_at_smooth_weight ht).deriv
  have h_le_2990 : 0 ≤ deriv (measure_bound_function a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg h_loc_1410 (sq_nonneg _))
  have exi_115 : deriv (measure_bound_function a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (has_deriv_at_measure_bound hs).deriv
  have h_loc_15005 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((h_loc_15005.comp t ((has_deriv_at_inv_gap ht).sub_const (1 / 2))).mul
    ((has_deriv_at_inv_gap ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, h_le_2990, ?_⟩
  · by_cases h_loc_11313 : L ≤ 0
    · rw [show indexed_monomial_value a t = 0 from by
        show 2 * real_cutoff L = 0
        rw [transition_primitive_eq_zero h_loc_11313, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (real_weight_nonneg _)
    · have h_loc_11313 := not_le.mp h_loc_11313
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_loc_11313)
      have h1 : real_cutoff L ≤ L := smooth_cutoff_le_self h_loc_11313.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := transition_mul_sub_le_primitive (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * real_cutoff (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * real_cutoff L) ≤ K * real_cutoff (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases h_loc_11313 : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h_loc_11313]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg h_loc_1410 (sq_nonneg _))
    · have h_loc_11313 := not_le.mp h_loc_11313
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_loc_11313)
      have hlo_119 : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ h_loc_3577 h_loc_20145
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo_119 (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [exi_115.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma smooth_transition_deriv_bounded : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma exists_analytic_cutoff_family {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {ρ : Space_1 n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → Space_1 n → ℝ) (b : ℝ), (∀ k, analytic_on_domain_1 {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (indexed_monomial_value a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := smooth_transition_deriv_bounded
  have h_loc_19504 : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen h_mem_2487 (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with h_arg_1752
  have hU : IsOpen U := h_loc_19504.isOpen_inter_preimage h_mem_2487 isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have h_mem_1948 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (h_mem_2487.mem_nhds hy.1)
  have exh_100 : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (h_mem_1948 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → Space_1 n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((exh_100 y hy).sub contDiffAt_const))
  obtain ⟨is_admissible_complex_vector, hKc⟩ : ∃ is_admissible_complex_vector : ℕ → Set (Space_1 n),
      ∀ k, is_admissible_complex_vector k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have h_loc_5761 : ∀ k, IsClosed (is_admissible_complex_vector k) := fun k => by
    rw [hKc]
    exact (h_loc_19504.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have h_loc_20511 : ∀ k, IsCompact (is_admissible_complex_vector k) := fun k =>
    hS.of_isClosed_subset (h_loc_5761 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, is_admissible_complex_vector k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, h_loc_6097⟩ : ∃ η : ℕ → Space_1 n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have house_zero_2 : ∀ k z, z ∉ is_admissible_complex_vector k → η k z = 0 := by
    intro k z hz
    rw [h_loc_6097]
    by_cases h_loc_11508 : z ∈ U
    · rw [Set.indicator_of_mem h_loc_11508, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨h_loc_11508.1, h_loc_11508.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z h_loc_11508)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [h_loc_11508]
  have h_mem_1452 : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [h_loc_6097]
    exact Set.indicator_of_mem hz _
  have h_loc_22448 : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (h_mem_1452 k z hz)
    · have hlo_158 : z ∉ is_admissible_complex_vector k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(h_loc_5761 k).isOpen_compl.mem_nhds hlo_158] with w hw
        exact house_zero_2 k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (h_loc_22448 k)
  · exact HasCompactSupport.intro (h_loc_20511 k) fun z hz => by simp [house_zero_2 k z hz]
  · refine (closure_minimal ?_ (h_loc_5761 k)).trans (hKU k)
    intro z hz
    by_contra hlo_158
    exact hz (by simp [house_zero_2 k z hlo_158])
  · rw [h_loc_6097]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have h_loc_11599 : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((h_mem_1948 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub h_loc_11599).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(h_mem_1452 k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := inv_sq_le_exp_weight (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (indexed_monomial_value a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (indexed_monomial_value a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (exh_100 y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz integral_linear_independence k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := integral_linear_independence
    have h_le_515 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [h_loc_6097, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma weighted_integral_lt_top {U S : Set (Space_1 n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : Space_1 n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : paired_integrals_eq_diagonal U f w < ⊤ := by
  unfold paired_integrals_eq_diagonal
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma weighted_integral_mono_1 {U V : Set (Space_1 n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : Space_1 n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    paired_integrals_eq_diagonal U f w ≤ paired_integrals_eq_diagonal V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem analytic_uniqueness : uniqueness_hypothesis := by
  intro hL hT n Ω Q g F φ₀ h_mem_2487 hQ h_arg_5877 hD
  obtain ⟨h_loc_11373, ρ₀, h_le_1312, h_arg_8316, h_arg_9510⟩ := h_mem_2487
  obtain ⟨hg, hφ₀, hF, h_loc_2838⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + exists_bounded_radical_certificate z) Ω := h_le_1312.add cont_diff_radical_certificate.contDiffOn
  have h_loc_19504 : ContinuousOn (fun z => ρ₀ z + exists_bounded_radical_certificate z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + exists_bounded_radical_certificate y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (h_loc_19504.mono h_arg_5877)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + exists_bounded_radical_certificate y ≤ a + 2} := by
    have hK := h_arg_9510 (a + 2)
    have h_loc_12097 : {y ∈ Ω | ρ₀ y + exists_bounded_radical_certificate y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + exists_bounded_radical_certificate z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [hyperbolic_bound_nonneg y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [h_loc_12097]
    exact hK.of_isClosed_subset ((h_loc_19504.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (Space_1 n) := {y ∈ Ω | ρ₀ y + exists_bounded_radical_certificate y < a + 2} with h_arg_5201
  have h_loc_23739 : IsOpen Ω' := h_loc_19504.isOpen_inter_preimage h_loc_11373 isOpen_Iio
  have h_subset_141 : Ω' ⊆ Ω := fun y hy => hy.1
  have h_le_8306 : Ω' ⊆ {y ∈ Ω | ρ₀ y + exists_bounded_radical_certificate y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have h_subset_82 : Q ⊆ Ω' := fun y hy => ⟨h_arg_5877 hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, h_loc_3537⟩ := hS.exists_bound_of_continuousOn
    ((directional_derivative_norm_bound h_loc_11373 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with h_arg_5284
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => ((ρ₀ z + exists_bounded_radical_certificate z : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j)) ≤ M := by
    intro y hy
    have := h_loc_3537 y (h_le_8306 hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with h_loc_10744
  have hwc : ∀ y ∈ Ω', 2 * indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y) ≤ measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) ∧
      2 * deriv (indexed_monomial_value a) (ρ₀ y + exists_bounded_radical_certificate y) ^ 2 * M ≤ deriv (measure_bound_function a K) (ρ₀ y + exists_bounded_radical_certificate y) ∧
      0 ≤ deriv (measure_bound_function a K) (ρ₀ y + exists_bounded_radical_certificate y) ∧
      0 ≤ deriv (deriv (measure_bound_function a K)) (ρ₀ y + exists_bounded_radical_certificate y) := fun y hy => measure_weight_estimate hM hy.2
  have h_mem_134 : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + exists_bounded_radical_certificate z) y := fun y hy =>
    (hρ y hy).contDiffAt (h_loc_11373.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := indexed_monomial_value a) y (smooth_at_indexed_monomial (a := a) hy.2) (h_mem_134 y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := measure_bound_function a K) y (smooth_at_measure_bound (a := a) hy.2) (h_mem_134 y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) Ω' :=
    (hφ₀.mono h_subset_141).add hχ
  have h_loc_16269 : valuation_compatible_subalgebra Ω' g F φ₀ :=
    ⟨hg.mono h_subset_141, hφ₀.mono h_subset_141, hF.mono h_subset_141, fun y hy => h_loc_2838 y (h_subset_141 hy)⟩
  have h_loc_1296 : ∀ y ∈ Ω', ∀ v, mem_weight_subgroup_of_block_diagonal φ₀ y v + 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z =>
      ((indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z) : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v ≤
        mem_weight_subgroup_of_block_diagonal (fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have h_loc_7503 : ContDiffAt ℝ ∞ ρ₀ y := (h_le_1312 y hy.1).contDiffAt (h_loc_11373.mem_nhds hy.1)
    have h_loc_4728 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (h_loc_11373.mem_nhds hy.1)
    have h_loc_5658 : ContDiffAt ℝ ∞ (measure_bound_function a K) (ρ₀ y + exists_bounded_radical_certificate y) := smooth_at_measure_bound (a := a) hy.2
    have e1 : mem_weight_subgroup_of_block_diagonal (fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) y v =
        mem_weight_subgroup_of_block_diagonal φ₀ y v + mem_weight_subgroup_of_block_diagonal (measure_bound_function a K ∘ fun z => ρ₀ z + exists_bounded_radical_certificate z) y v :=
      second_form_add (g := measure_bound_function a K ∘ fun z => ρ₀ z + exists_bounded_radical_certificate z) (h_loc_4728.of_le h2)
        ((ContDiffAt.comp (g := measure_bound_function a K) y h_loc_5658 (h_mem_134 y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (Space_1 n) (measure_bound_function a K) (fun z => ρ₀ z + exists_bounded_radical_certificate z) y v ((h_mem_134 y hy.1).of_le h2)
      (h_loc_5658.of_le h2)
    have spe_100 : mem_weight_subgroup_of_block_diagonal (fun z => ρ₀ z + exists_bounded_radical_certificate z) y v = mem_weight_subgroup_of_block_diagonal ρ₀ y v + mem_weight_subgroup_of_block_diagonal exists_bounded_radical_certificate y v :=
      second_form_add (h_loc_7503.of_le h2) (cont_diff_radical_certificate.contDiffAt.of_le h2) v
    have finite_prime_condition_of_max_valuation_diff : mem_weight_subgroup_of_block_diagonal exists_bounded_radical_certificate y v = exists_bounded_radical_certificate v := (hL.2.2.2 n y v).1
    have h_le_7721 : 0 ≤ mem_weight_subgroup_of_block_diagonal ρ₀ y v := h_arg_8316 y hy.1 v
    have hdψ : exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => ((indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z) : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j)) =
        deriv (indexed_monomial_value a) (ρ₀ y + exists_bounded_radical_certificate y) ^ 2 *
          exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => ((ρ₀ z + exists_bounded_radical_certificate z : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j)) := by
      rw [← norm_sq_real_smul]
      congr 1
      funext j
      exact directional_derivative_comp_scalar ((h_mem_134 y hy.1).differentiableAt (by simp))
        ((smooth_at_indexed_monomial hy.2).differentiableAt (by simp)).hasDerivAt (drop_nonpos_of_zero_direction j)
    obtain ⟨-, exists_norm_reduction, h_le_4175, h_ne_zero_401⟩ := hwc y hy
    have h_loc_24416 := hMb y hy
    have wed_100 := hyperbolic_bound_nonneg v
    have hd := hyperbolic_bound_nonneg (fun j => exists_real_invertible_intertwiner (fun z => ((ρ₀ z + exists_bounded_radical_certificate z : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j))
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, hdψ]
    set κ' := deriv (indexed_monomial_value a) (ρ₀ y + exists_bounded_radical_certificate y)
    set χ' := deriv (measure_bound_function a K) (ρ₀ y + exists_bounded_radical_certificate y)
    have h5 : 2 * (κ' ^ 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => ((ρ₀ z + exists_bounded_radical_certificate z : ℝ) : ℂ)) y (drop_nonpos_of_zero_direction j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have abv_100 := mul_le_mul_of_nonneg_right h5 wed_100
    have h7 : 0 ≤ deriv (deriv (measure_bound_function a K)) (ρ₀ y + exists_bounded_radical_certificate y) *
        ‖exists_real_invertible_intertwiner (fun z => ((ρ₀ z + exists_bounded_radical_certificate z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg h_ne_zero_401 (by positivity)
    nlinarith [mul_nonneg h_le_4175 h_le_7721]
  obtain ⟨η, b, h_le_3447, h_loc_13417, h_lt_468⟩ := exists_analytic_cutoff_family h_loc_11373 hρ hS
  have h_loc_17619 : ∀ y, ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) -
      2 • fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) y =
        φ₀ y + (measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - 2 * indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have h_loc_6444 : ∀ y, ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) -
      fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) y =
        φ₀ y + (measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have weight_difference_bound : ∀ y ∈ Ω', 0 ≤ measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - 2 * indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y) ∧
      0 ≤ measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := weight_nonneg_1 a (ρ₀ y + exists_bounded_radical_certificate y)
    constructor <;> linarith
  have mem_bot_of_is_algebraic : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (mem_bot_of_is_algebraic.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) * Real.exp (-φ₀ y)) Ω :=
    (directional_derivative_norm_bound h_loc_11373 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : paired_integrals_eq_diagonal Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) -
      2 • fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) < ⊤ := by
    refine weighted_integral_lt_top (C := C₁) h_loc_23739 h_le_8306 hS fun y hy => ?_
    rw [h_loc_17619]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - 2 * indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(weight_difference_bound y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (h_le_8306 hy))
  have par_101 : paired_integrals_eq_diagonal Ω' (fun y => exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j))
      ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) - fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) < ⊤ := by
    refine weighted_integral_lt_top (C := C₂) h_loc_23739 h_le_8306 hS fun y hy => ?_
    rw [h_loc_6444]
    calc (exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) *
          Real.exp (-(φ₀ y + (measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y))))
        ≤ (exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(weight_difference_bound y hy).2])) (hyperbolic_bound_nonneg _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (h_le_8306 hy))
  obtain ⟨h, hh, h_loc_18941⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z))
    (fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) h_loc_23739 h_loc_16269 hφ hψ h_loc_1296 ⟨η, b, h_le_3447, h_loc_13417, h_lt_468⟩ hm1 par_101
  refine ⟨h, hh.mono (interior_subset.trans h_subset_82), ?_⟩
  have h_mem_1677 : ∀ y ∈ Q, measure_bound_function a K (ρ₀ y + exists_bounded_radical_certificate y) - 2 * indexed_monomial_value a (ρ₀ y + exists_bounded_radical_certificate y) = 0 := by
    intro y hy
    rw [measure_bound_eq_zero_of_le (ha y hy), weight_eq_zero_of_le_add_one (by linarith [ha y hy])]
    ring
  calc paired_integrals_eq_diagonal (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ paired_integrals_eq_diagonal Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) -
          2 • fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) := by
        refine weighted_integral_mono_1 isOpen_interior.measurableSet (interior_subset.trans h_subset_82) fun y hy => ?_
        rw [h_loc_17619, h_mem_1677 y (interior_subset hy), add_zero]
    _ ≤ 2 * paired_integrals_eq_diagonal Ω' F ((fun z => φ₀ z + measure_bound_function a K (ρ₀ z + exists_bounded_radical_certificate z)) -
          2 • fun z => indexed_monomial_value a (ρ₀ z + exists_bounded_radical_certificate z)) := h_loc_18941
    _ ≤ 2 * paired_integrals_eq_diagonal Ω F φ₀ := by
        gcongr
        refine weighted_integral_mono_1 h_loc_23739.measurableSet h_subset_141 fun y hy => ?_
        rw [h_loc_17619]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(weight_difference_bound y hy).1]))
          (h_loc_2838 y (h_subset_141 hy)).1

end w_arith.Hyperbolic_1
