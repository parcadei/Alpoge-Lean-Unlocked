import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace core_transfer_condition_holds

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)

variable {n : ℕ}

theorem is_term_grouped_coefficients {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space_1 n → F} {y : Space_1 n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem directional_form_congr {f g : Space_1 n → ℝ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

theorem second_form_add {f g : Space_1 n → ℝ} {y : Space_1 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + g z) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  obtain ⟨hf1, hf2⟩ := is_term_grouped_coefficients hf
  obtain ⟨hg1, hg2⟩ := is_term_grouped_coefficients hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem weight_subgroup_sub {f g : Space_1 n → ℝ} {y : Space_1 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z - g z) y v = mem_weight_subgroup_of_block_diagonal f y v - mem_weight_subgroup_of_block_diagonal g y v := by
  obtain ⟨hf1, hf2⟩ := is_term_grouped_coefficients hf
  obtain ⟨hg1, hg2⟩ := is_term_grouped_coefficients hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem block_weight_smul_eq {f : Space_1 n → ℝ} {y : Space_1 n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : Space_1 n) : mem_weight_subgroup_of_block_diagonal (fun z => c * f z) y v = c * mem_weight_subgroup_of_block_diagonal f y v := by
  obtain ⟨hf1, hf2⟩ := is_term_grouped_coefficients hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem directional_deriv_const (c : ℝ) (y v : Space_1 n) : mem_weight_subgroup_of_block_diagonal (fun _ => c) y v = 0 := by
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  simp

theorem levi_form_mul {f g : Space_1 n → ℝ} {y : Space_1 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z * g z) y v = f y * mem_weight_subgroup_of_block_diagonal g y v + mem_weight_subgroup_of_block_diagonal f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := is_term_grouped_coefficients hf
  obtain ⟨hg1, hg2⟩ := is_term_grouped_coefficients hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem complex_derivative_of_real_function (f : Space_1 n → ℝ) (y v : Space_1 n) :
    complex_directional_term f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [complex_directional_term, Hyperbolic_1.exists_real_invertible_intertwiner, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem real_part_directional_product (f g : Space_1 n → ℝ) (y v : Space_1 n) :
    2 * (complex_directional_term f y v * conj (complex_directional_term g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [complex_derivative_of_real_function, complex_derivative_of_real_function]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem abs_levi_form_le_norm_second_derivative (f : Space_1 n → ℝ) (y v : Space_1 n) :
    |mem_weight_subgroup_of_block_diagonal f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold Hyperbolic_1.mem_weight_subgroup_of_block_diagonal
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : Space_1 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem fderiv_antiholomorphic_derivative {g : Space_1 n → ℂ} {y : Space_1 n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : Space_1 n) : fderiv ℝ (fun z => directional_derivative g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => directional_derivative g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [Hyperbolic_1.directional_derivative]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem directional_derivatives_commute {g : Space_1 n → ℂ} {y : Space_1 n} (hg : ContDiffAt ℝ 2 g y) (u v : Space_1 n) :
    directional_derivative (fun z => directional_derivative g z u) y v = directional_derivative (fun z => directional_derivative g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (is_term_grouped_coefficients hg).2
  show (fderiv ℝ (fun z => directional_derivative g z u) y v + I * fderiv ℝ (fun z => directional_derivative g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => directional_derivative g z v) y u + I * fderiv ℝ (fun z => directional_derivative g z v) y (I • u)) / 2
  rw [fderiv_antiholomorphic_derivative hd, fderiv_antiholomorphic_derivative hd, fderiv_antiholomorphic_derivative hd, fderiv_antiholomorphic_derivative hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem complex_directional_term_add {f g : Space_1 n → ℝ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space_1 n) :
    complex_directional_term (fun z => f z + g z) y v = complex_directional_term f y v + complex_directional_term g y v := by
  rw [complex_derivative_of_real_function, complex_derivative_of_real_function, complex_derivative_of_real_function, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem directional_term_congr {f g : Space_1 n → ℝ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    complex_directional_term f y v = complex_directional_term g y v := by
  rw [complex_derivative_of_real_function, complex_derivative_of_real_function, h.fderiv_eq]

theorem local_derivation_defect_add {τ₁ τ₂ : Space_1 n → ℝ} {y : Space_1 n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : Space_1 n → ℝ) (a : Space_1 n) (b : ℂ) :
    local_derivation_defect (τ₁ + τ₂) φ y a b = local_derivation_defect τ₁ φ y a b + local_derivation_defect τ₂ φ y a b := by
  have hl := second_form_add h1 h2 a
  have hr := complex_directional_term_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [local_derivation_defect, Pi.add_apply]
  rw [show (τ₁ + τ₂ : Space_1 n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem interpolant_error_le (φ : Space_1 n → ℝ) (y a : Space_1 n) (b : ℂ) : local_derivation_defect 0 φ y a b = 0 := by
  have hl : mem_weight_subgroup_of_block_diagonal (0 : Space_1 n → ℝ) y a = 0 := directional_deriv_const 0 y a
  simp [local_derivation_defect, hl, complex_derivative_of_real_function]

theorem derivation_defect_sum (k : ℕ) (t : Fin k → Space_1 n → ℝ) (φ : Space_1 n → ℝ) (y a : Space_1 n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    local_derivation_defect (∑ i, t i) φ y a b = ∑ i, local_derivation_defect (t i) φ y a b := by
  induction k with
  | zero => simp [interpolant_error_le]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, local_derivation_defect_add (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem local_derivation_defect_congr {τ τ' φ φ' : Space_1 n → ℝ} {y : Space_1 n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : Space_1 n) (b : ℂ) : local_derivation_defect τ φ y a b = local_derivation_defect τ' φ' y a b := by
  simp only [local_derivation_defect]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, directional_form_congr hτ, directional_form_congr hφ, directional_term_congr hτ]

theorem fderiv_eq_zero_of_eventually_zero {f : Space_1 n → ℂ} {z : Space_1 n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem continuous_of_zero_off_closed {F : Space_1 n → ℂ} {K O : Set (Space_1 n)} (hK : IsClosed K) (h_loc_11628 : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have hlo_158 : z ∉ K := fun h => hz (h_loc_11628 h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds hlo_158] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem analytic_on_directional_combination {O : Set (Space_1 n)} {θ : Space_1 n → ℂ} (hθ : analytic_on_domain_1 O θ) (c : ℂ) (v : Space_1 n) :
    analytic_on_domain_1 O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem integrable_fderiv_apply {h : Space_1 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space_1 n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem integral_fderiv_eq_zero {h : Space_1 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space_1 n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrable_fderiv_apply hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem integral_directional_combination_eq_zero {h : Space_1 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : Space_1 n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrable_fderiv_apply hc hs v) ((integrable_fderiv_apply hc hs _).const_mul c),
    integral_const_mul, integral_fderiv_eq_zero hc hs, integral_fderiv_eq_zero hc hs]
  simp

theorem integral_operator_localization {O : Set (Space_1 n)} {g θ : Space_1 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : analytic_on_domain_1 O θ) (D : (Space_1 n → ℂ) → Space_1 n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (height_bound_prod : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (h_loc_17786 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (fderiv_eq_zero_of_eventually_zero (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (fderiv_eq_zero_of_eventually_zero ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (continuous_of_zero_off_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul h_loc_17786.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have mem_period_index_set : Integrable (fun z => D g z * θ z) :=
    (continuous_of_zero_off_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA mem_period_index_set, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [height_bound_prod z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem commuting_nilpotent_derivation_reduction (constraint_indicator_product : DirectionalDerivativeIdentities) {O : Set (Space_1 n)} {g θ : Space_1 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : analytic_on_domain_1 O θ) (v : Space_1 n) :
    analytic_on_domain_1 O (fun z => g z * θ z) ∧ analytic_on_domain_1 O (fun z => conj (θ z)) ∧
    analytic_on_domain_1 O (fun z => exists_real_invertible_intertwiner θ z v) ∧ analytic_on_domain_1 O (fun z => directional_derivative θ z v) ∧
    ∫ y in O, g y * exists_real_invertible_intertwiner θ y v = -∫ y in O, exists_real_invertible_intertwiner g y v * θ y ∧
    ∫ y in O, g y * directional_derivative θ y v = -∫ y in O, directional_derivative g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have lie_derivation_defects : ∀ f : Space_1 n → ℂ, (fun z => exists_real_invertible_intertwiner f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [Hyperbolic_1.exists_real_invertible_intertwiner]
    ring
  have eB : ∀ f : Space_1 n → ℂ, (fun z => directional_derivative f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have packing_degree_bound_1 : analytic_on_domain_1 O (fun z => exists_real_invertible_intertwiner θ z v) := by
    rw [lie_derivation_defects]
    exact analytic_on_directional_combination ⟨h1, h2, h3⟩ (-I) v
  have span_pow_le_derivation_filtration : analytic_on_domain_1 O (fun z => directional_derivative θ z v) := by
    rw [eB]
    exact analytic_on_directional_combination ⟨h1, h2, h3⟩ I v
  have eval_annihilator_eq_zero_iff : analytic_on_domain_1 O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have residue_difference_mem : analytic_on_domain_1 O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := eval_annihilator_eq_zero_iff.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have h_loc_23986 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨eval_annihilator_eq_zero_iff, residue_difference_mem, packing_degree_bound_1, span_pow_le_derivation_filtration, ?_, ?_⟩
  · refine integral_operator_localization hO hg ⟨h1, h2, h3⟩ (fun f z => exists_real_invertible_intertwiner f z v)
      (fun f z h => by simp [Hyperbolic_1.exists_real_invertible_intertwiner, h]) ?_
      (fun z hz => (constraint_indicator_product.ring n g θ z v (dg z hz) (h_loc_23986 z)).2.2.2.2.1)
      (fun z hz => (constraint_indicator_product.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      packing_degree_bound_1.1.continuous
    have := integral_directional_combination_eq_zero hP1 eval_annihilator_eq_zero_iff.2.1 (-I) v
    rw [← this, ← lie_derivation_defects]
  · refine integral_operator_localization hO hg ⟨h1, h2, h3⟩ (fun f z => directional_derivative f z v)
      (fun f z h => by simp [Hyperbolic_1.directional_derivative, h]) ?_
      (fun z hz => (constraint_indicator_product.ring n g θ z v (dg z hz) (h_loc_23986 z)).2.2.2.2.2)
      (fun z hz => (constraint_indicator_product.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      span_pow_le_derivation_filtration.1.continuous
    exact integral_directional_combination_eq_zero hP1 eval_annihilator_eq_zero_iff.2.1 I v

end core_transfer_condition_holds

theorem core_transfer_condition_holds : core_transfer_condition := by
  intro constraint_indicator_product
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨core_transfer_condition_holds.second_form_add hf hg v, core_transfer_condition_holds.weight_subgroup_sub hf hg v,
      core_transfer_condition_holds.block_weight_smul_eq hf c v, core_transfer_condition_holds.directional_deriv_const c y v, ?_⟩
    rw [core_transfer_condition_holds.levi_form_mul hf hg v, core_transfer_condition_holds.real_part_directional_product]
  · intro n f g y v
    exact ⟨core_transfer_condition_holds.abs_levi_form_le_norm_second_derivative f y v, fun h => core_transfer_condition_holds.directional_form_congr h v⟩
  · intro n g y u v hg
    exact core_transfer_condition_holds.directional_derivatives_commute hg u v
  · intro n O g θ v hO hg hθ
    exact core_transfer_condition_holds.commuting_nilpotent_derivation_reduction constraint_indicator_product hO hg hθ v
  · intro n k t φ y a b h
    exact core_transfer_condition_holds.derivation_defect_sum k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => core_transfer_condition_holds.local_derivation_defect_congr h1 h2 a b, fun hy => ?_⟩
    rw [core_transfer_condition_holds.local_derivation_defect_congr (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, core_transfer_condition_holds.interpolant_error_le]

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
