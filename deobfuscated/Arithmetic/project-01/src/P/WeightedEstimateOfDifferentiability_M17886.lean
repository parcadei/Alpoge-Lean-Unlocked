import P.AnalyticOnConjugate_M72681
import P.SmoothDifferentialComparison_M62138

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace w_arith.Hyperbolic_1.CompactContinuity

open DerivativeEstimates DifferentiableFunction

variable {n : ℕ}

private lemma continuous_of_zero_off_compact {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space_1 n)}
    {f : Space_1 n → E} (h_mem_2487 : IsOpen Ω) (hK : IsCompact K) (h_subset_14 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (h_mem_2487.mem_nhds hy)
  · have hlo_123 : y ∉ K := fun h => hy (h_subset_14 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hlo_123] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma mem_lp_of_continuous_on_compact_support {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space_1 n)}
    {f : Space_1 n → E} (p : ENNReal) (h_mem_2487 : IsOpen Ω) (hK : IsCompact K) (h_subset_14 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (continuous_of_zero_off_compact h_mem_2487 hK h_subset_14 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma continuous_on_directional_derivative_1 {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space_1 n) : ContinuousOn (fun y => directional_derivative g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_mem_2487 (by simp)
  unfold directional_derivative
  fun_prop

private lemma continuous_on_directional_eval {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space_1 n) : ContinuousOn (fun y => exists_real_invertible_intertwiner g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_mem_2487 (by simp)
  unfold exists_real_invertible_intertwiner
  fun_prop


private lemma directional_derivative_zero_off_support {θ : Space_1 n → ℂ} (y : Space_1 n) (hy : y ∉ tsupport θ) (v : Space_1 n) :
    directional_derivative θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [directional_derivative, this]

private lemma directional_eval_eq_zero_off_tsupport {θ : Space_1 n → ℂ} (y : Space_1 n) (hy : y ∉ tsupport θ) (v : Space_1 n) :
    exists_real_invertible_intertwiner θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [exists_real_invertible_intertwiner, this]

private lemma norm_exp_half_mul_sq (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma exp_half_mul_exp_neg_half (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma exp_neg_half_mul_exp_half (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, exp_half_mul_exp_neg_half]

private lemma mem_lp_two_of_lintegral_sq_lt_top {μ : Measure (Space_1 n)} {f : Space_1 n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma finite_integral_vector_norm_sq {μ : Measure (Space_1 n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : Space_1 n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma directional_derivative_add_2 (g : Space_1 n → ℂ) (y u v : Space_1 n) : directional_derivative g y (u + v) = directional_derivative g y u + directional_derivative g y v := by
  simp only [directional_derivative, smul_add, map_add]
  ring

private lemma directional_derivative_smul (g : Space_1 n → ℂ) (y : Space_1 n) (c : ℂ) (v : Space_1 n) :
    directional_derivative g y (c • v) = conj c * directional_derivative g y v := by
  have key : ∀ w : Space_1 n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [directional_derivative]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma directional_derivative_zero_2 (g : Space_1 n → ℂ) (y : Space_1 n) : directional_derivative g y 0 = 0 := by
  simp [directional_derivative]

private lemma directional_derivative_eq_coordinate_sum (g : Space_1 n → ℂ) (y v : Space_1 n) :
    directional_derivative g y v = ∑ i, conj (v i) * directional_derivative g y (drop_nonpos_of_zero_direction i) := by
  have wed_100 : v = ∑ i, v i • drop_nonpos_of_zero_direction i := by
    ext j
    simp [drop_nonpos_of_zero_direction, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), directional_derivative g y (∑ i ∈ s, v i • drop_nonpos_of_zero_direction i) = ∑ i ∈ s, conj (v i) * directional_derivative g y (drop_nonpos_of_zero_direction i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [directional_derivative_zero_2]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directional_derivative_add_2, directional_derivative_smul, ih]
  conv_lhs => rw [wed_100]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem weighted_estimate_of_differentiability (hW : analytic_map_differential_condition) {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω)
    {g : Space_1 n → ℂ} {F φ₀ φ ψ : Space_1 n → ℝ} (hD : valuation_compatible_subalgebra Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_loc_1296 : ∀ y ∈ Ω, ∀ v, mem_weight_subgroup_of_block_diagonal φ₀ y v + 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v ≤
      mem_weight_subgroup_of_block_diagonal φ y v)
    (η : ℕ → Space_1 n → ℝ) (b : ℝ) (hη : ∀ k, analytic_on_domain_1 Ω fun z => (η k z : ℂ))
    (h_arg_5993 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_loc_6048 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : paired_integrals_eq_diagonal Ω (fun y => exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) (φ - ψ) < ⊤)
    (hM : paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → Space_1 n → ℂ) (hθ : ∀ j, analytic_on_domain_1 Ω (θ j)) :
    ‖∑ j, ∫ y, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y‖ ^ 2 ≤ 2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have h_measurable_35 : MeasurableSet Ω := h_mem_2487.measurableSet
  obtain ⟨hgs, h_arg_12487, hFc, h_finite_24⟩ := hD
  set w₂ : Space_1 n → ℝ := fun y => φ y - ψ y with h_arg_9254
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (Space_1 n) := ⋃ j, tsupport (θ j) with h_loc_10744
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have h_subset_14 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set subspace_discrepancy : Space_1 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * directional_derivative g y (drop_nonpos_of_zero_direction i) with h_arg_9886
  have h_cont_59 : ContinuousOn subspace_discrepancy Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (continuous_on_directional_derivative_1 h_mem_2487 hgs _)
  have hfv : MemLp subspace_discrepancy 2 (volume.restrict Ω) := by
    refine mem_lp_two_of_lintegral_sq_lt_top (h_cont_59.aestronglyMeasurable h_measurable_35) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_35 fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold exists_bounded_radical_certificate
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_arg_9886, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [norm_exp_half_mul_sq, mul_comm]
  set analytic_weight_condition_1 : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp subspace_discrepancy with h_arg_716
  set measure_estimate_of_continuous_graph : Space_1 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with h_arg_4278
  have hav : MemLp measure_estimate_of_continuous_graph 2 (volume.restrict Ω) := by
    refine (mem_lp_of_continuous_on_compact_support 2 h_mem_2487 hK h_subset_14 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [h_arg_4278, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp measure_estimate_of_continuous_graph with h_arg_14139
  set exists_monic_division_degree_bound : {ϑ : Space_1 n → ℂ // analytic_on_domain_1 Ω ϑ} × Fin n × Fin n → Space_1 n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1)) else 0) -
        (if i = p.2.1 then conj (directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2)) else 0)) with h_arg_8798
  have h_loc_17015 : ∀ p, MemLp (exists_monic_division_degree_bound p) 2 (volume.restrict Ω) := by
    intro p
    refine (mem_lp_of_continuous_on_compact_support 2 h_mem_2487 p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (continuous_on_directional_derivative_1 isOpen_univ p.1.2.1.contDiffOn (drop_nonpos_of_zero_direction p.2.1)).mono (subset_univ Ω)
      have h2 := (continuous_on_directional_derivative_1 isOpen_univ p.1.2.1.contDiffOn (drop_nonpos_of_zero_direction p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [h_arg_8798, vec, directional_derivative_zero_off_support y hy]
  set D : {ϑ : Space_1 n → ℂ // analytic_on_domain_1 Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (h_loc_17015 p).toLp (exists_monic_division_degree_bound p) with h_arg_1973
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with h_arg_7554
  have h_loc_19025 : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_loc_5837 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1) * (X : Space_1 n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2) * (X : Space_1 n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h_loc_17015 p).coeFn_toLp] with y hy
    simp only [h_arg_1973]
    rw [hy, PiLp.inner_apply]
    simp only [h_arg_8798, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : Space_1 n → ℂ // analytic_on_domain_1 Ω ϑ} → Space_1 n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (exists_real_invertible_intertwiner ϑ.1 y (drop_nonpos_of_zero_direction i)) with h_arg_2197
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (mem_lp_of_continuous_on_compact_support 2 h_mem_2487 ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuous_on_directional_eval isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [h_arg_2197, vec, directional_eval_eq_zero_off_tsupport y hy]
  set B : {ϑ : Space_1 n → ℂ // analytic_on_domain_1 Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with h_arg_4920
  have h_mem_255 : analytic_weight_condition_1 ∈ Z := by
    refine h_loc_19025 analytic_weight_condition_1 fun p => ?_
    rw [h_loc_5837]
    have theta_pos_1 := p.1.2
    calc _ = ∫ y in Ω, (directional_derivative g y (drop_nonpos_of_zero_direction p.2.2) * directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1) -
          directional_derivative g y (drop_nonpos_of_zero_direction p.2.1) * directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [h_arg_716]
          rw [hy]
          simp only [h_arg_9886, vec, PiLp.toLp_apply]
          linear_combination (directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1) * directional_derivative g y (drop_nonpos_of_zero_direction p.2.2) -
            directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2) * directional_derivative g y (drop_nonpos_of_zero_direction p.2.1)) * exp_half_mul_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_directional_derivative_product h_mem_2487 hgs theta_pos_1 _ _
          · intro y hy
            rw [directional_derivative_zero_off_support y (fun h => hy (theta_pos_1.2.2 h)), directional_derivative_zero_off_support y (fun h => hy (theta_pos_1.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : Space_1 n → ℂ // analytic_on_domain_1 Ω ϑ}) y v,
      conj (exists_real_invertible_intertwiner ϑ.1 y v) = directional_derivative (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := directional_derivative_conj (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((analytic_on_conjugate ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have h_mem_481 : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine h_loc_19025 (B ϑ) fun p => ?_
    rw [h_loc_5837]
    calc _ = ∫ y in Ω, (directional_derivative (fun z => conj (ϑ.1 z)) y (drop_nonpos_of_zero_direction p.2.2) * directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1) -
          directional_derivative (fun z => conj (ϑ.1 z)) y (drop_nonpos_of_zero_direction p.2.1) * directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [h_arg_4920]
          rw [hy]
          simp only [h_arg_2197, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.1) * conj (exists_real_invertible_intertwiner ϑ.1 y (drop_nonpos_of_zero_direction p.2.2)) -
            directional_derivative p.1.1 y (drop_nonpos_of_zero_direction p.2.2) * conj (exists_real_invertible_intertwiner ϑ.1 y (drop_nonpos_of_zero_direction p.2.1))) * exp_half_mul_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_directional_derivative_product h_mem_2487 (analytic_on_conjugate ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [directional_derivative_zero_off_support y (fun h => hy (p.1.2.2.2 h)), directional_derivative_zero_off_support y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with h_arg_7708
  have h_mem_874 : A' ∈ Z := Z.starProjection_apply_mem A
  have h_loc_14619 : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪analytic_weight_condition_1, A⟫_ℂ = ⟪analytic_weight_condition_1, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal h_mem_255 h_loc_14619
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (h_mem_481 ϑ) h_loc_14619
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : Space_1 n → Space_1 n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y i with h_arg_9189
  set t : Space_1 n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (directional_derivative (θ j) y (drop_nonpos_of_zero_direction j))
    with h_arg_10601
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable h_measurable_35
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have h_loc_3810 : paired_integrals_eq_diagonal Ω (fun y => exists_bounded_radical_certificate (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_35 fun y _ => ?_) (finite_integral_vector_norm_sq A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold exists_bounded_radical_certificate
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_arg_9189, Pi.sub_apply]
    rw [norm_exp_half_mul_sq, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [h_arg_9254]
  have h_loc_16294 : ∀ j, ContinuousOn (fun y => directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)) Ω := fun j =>
    (continuous_on_directional_derivative_1 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ h_measurable_35
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (h_loc_16294 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with h_loc_18331
  have h_integrable_31 : IntegrableOn (fun y => ‖∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (mem_lp_of_continuous_on_compact_support 1 h_mem_2487 hK h_subset_14 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => h_loc_16294 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j) = 0 := fun j =>
        directional_derivative_zero_off_support y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have h_le_6537 : paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [h_loc_18331, ofReal_integral_eq_lintegral_ofReal h_integrable_31 (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun h_measurable_35 fun y _ => ?_
    congr 1
    simp only [h_arg_10601]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)‖ ^ 2) * e
  have hT : ∀ ϑ, analytic_on_domain_1 Ω ϑ → ∫ y in Ω, (∑ j, α' y j * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ theta_pos_1
    have ha : ∫ y in Ω, (∑ j, α' y j * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, theta_pos_1⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, theta_pos_1⟩).coeFn_toLp] with y hy
      simp only [h_arg_4920]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_arg_2197, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, h_arg_9189]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [h_arg_9254]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y i * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i)) * e
    have hc' : ⟪B ⟨ϑ, theta_pos_1⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, theta_pos_1⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [h_arg_4920, h_arg_14139]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_arg_2197, h_arg_4278, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i)) * exp_neg_half_mul_exp_half (w₂ y)
    have h_integrable_48 : ∀ i, Integrable (fun y => conj (θ i y) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i)) := fun i => by
      refine memLp_one_iff_integrable.1 (mem_lp_of_continuous_on_compact_support 1 h_mem_2487 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (continuous_on_directional_eval isOpen_univ theta_pos_1.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have h_integrable_21 : ∀ i, Integrable (fun y => conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (mem_lp_of_continuous_on_compact_support 1 h_mem_2487 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (continuous_on_directional_derivative_1 isOpen_univ (hθ i).1.contDiffOn _))).mul
          theta_pos_1.1.continuous).continuousOn
      · intro y hy
        simp [directional_derivative_zero_off_support y hy]
    have h_loc_4648 : ∀ i, ∫ y, conj (θ i y) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i) = -∫ y, conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i)) * ϑ y :=
      fun i => by
        rw [directional_integration_by_parts h_mem_2487 ((analytic_on_conjugate (hθ i)).1.of_le (by simp)).contDiffOn theta_pos_1 (drop_nonpos_of_zero_direction i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [directional_derivative_conj ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, theta_pos_1⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, theta_pos_1⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => h_integrable_48 i]
          simp only [h_loc_4648, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => h_integrable_21 i).symm
      _ = ∫ y in Ω, ∑ i, conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (theta_pos_1.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun h_measurable_35 fun y _ => ?_
          simp only [h_arg_10601]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (directional_derivative (θ i) y (drop_nonpos_of_zero_direction i))) * ϑ y)) * e
  have hS : ∀ ϑ, analytic_on_domain_1 Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * directional_derivative ϑ y (drop_nonpos_of_zero_direction j) - α' y j * directional_derivative ϑ y (drop_nonpos_of_zero_direction k)) = 0 := by
    intro ϑ theta_pos_1 j k
    have h0 : ⟪D (⟨ϑ, theta_pos_1⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, theta_pos_1⟩, j, k), rfl⟩) h_mem_874
    rw [h_loc_5837] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [h_arg_9189]
    ring
  have hL := smooth_differential_comparison hW h_mem_2487 h_arg_12487 (fun y hy v => (h_finite_24 y hy).2 v |>.1) hφ hψ h_loc_1296 η b hη h_arg_5993 h_loc_6048 α' t
    hα ht h_loc_3810 (h_le_6537 ▸ ENNReal.ofReal_lt_top) hT hS
  have h_integrable_75 : ∀ i, Integrable (fun y => directional_derivative g y (drop_nonpos_of_zero_direction i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (mem_lp_of_continuous_on_compact_support 1 h_mem_2487 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (continuous_on_directional_derivative_1 h_mem_2487 hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have h_loc_2888 : ‖∑ j, ∫ y, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y‖ = ‖⟪analytic_weight_condition_1, A⟫_ℂ‖ := by
    have h : ⟪analytic_weight_condition_1, A⟫_ℂ = -conj (∑ j, ∫ y, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y) := by
      calc ⟪analytic_weight_condition_1, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [h_arg_716, h_arg_14139]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [h_arg_9886, h_arg_4278, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (directional_derivative g y (drop_nonpos_of_zero_direction i)) * conj (θ i y))) *
              exp_neg_half_mul_exp_half (w₂ y)
        _ = ∫ y, -conj (∑ j, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => h_integrable_75 i]
    rw [h, norm_neg, Complex.norm_conj]
  have valuation_extension_6 : ‖⟪analytic_weight_condition_1, A'⟫_ℂ‖ₑ ^ 2 ≤ paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : Space_1 n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with h_loc_17518
    set c : Space_1 n → ℝ := fun y => mem_weight_subgroup_of_block_diagonal φ₀ y (α' y) * Real.exp (-φ y) with h_arg_12545
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(analytic_weight_condition_1 : Space_1 n → EuclideanSpace ℂ (Fin n)) y,
        (A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem h_measurable_35] with y hy h_mem_1621
      simp only [h_arg_716]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_loc_4627 : ∀ i, (A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [h_arg_9189]
        rw [← mul_assoc, exp_neg_half_mul_exp_half, one_mul]
      have hinner : ⟪subspace_discrepancy y, (A' : Space_1 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (directional_derivative g y (α' y)) := by
        rw [PiLp.inner_apply, directional_derivative_eq_coordinate_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_arg_9886, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, h_loc_4627]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (directional_derivative g y (drop_nonpos_of_zero_direction i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, h_arg_4045⟩ := h_finite_24 y h_mem_1621
      obtain ⟨hlo_200, hdb⟩ := h_arg_4045 (α' y)
      have h1 : ‖directional_derivative g y (α' y)‖ ≤ Real.sqrt (F y * mem_weight_subgroup_of_block_diagonal φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [h_arg_9254]
        ring
      have hac : a y * c y = (F y * mem_weight_subgroup_of_block_diagonal φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [h_loc_17518, h_arg_12545]
        linear_combination (F y * mem_weight_subgroup_of_block_diagonal φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 hlo_200), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ u : Space_1 n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable h_measurable_35
    have parabolic_automorphism_of_scale : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable h_measurable_35).mul (parabolic_lie_automorphism_exp_of_nilpotent_ad _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (h_arg_12487.fderiv_of_isOpen h_mem_2487 (m := 1) (by simp)).continuousOn_fderiv_of_isOpen h_mem_2487 le_rfl
    have hlm : AEStronglyMeasurable (fun y => mem_weight_subgroup_of_block_diagonal φ₀ y (α' y)) (volume.restrict Ω) := by
      have h_loc_7251 := (hL2.aestronglyMeasurable h_measurable_35).prodMk hα
      have hcont : Continuous (fun p : (Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) × Space_1 n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable h_loc_7251).congr (ae_of_all _ fun y => ?_)
      simp only [mem_weight_subgroup_of_block_diagonal]
    have parabolic_automorphism_and_mul_inv : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (parabolic_lie_automorphism_exp_of_nilpotent_ad _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two parabolic_automorphism_of_scale parabolic_automorphism_and_mul_inv
    simp only [Pi.mul_apply, hsq] at hH
    have h_loc_15793 : ‖⟪analytic_weight_condition_1, A'⟫_ℂ‖ₑ ≤ (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae exists_ad_nilpotent_eigenvector_of_row_pairings).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [h_loc_17518, nsmul_eq_mul]
    calc ‖⟪analytic_weight_condition_1, A'⟫_ℂ‖ₑ ^ 2 ≤ ((paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' h_loc_15793 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hlo_118 : 0 ≤ R := setIntegral_nonneg h_measurable_35 fun y _ => by positivity
  have h_le_4222 : ENNReal.ofReal (‖⟪analytic_weight_condition_1, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine valuation_extension_6.trans ?_
    calc paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α' y) * Real.exp (-φ y))
        ≤ paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← h_le_6537]
          gcongr
      _ = ENNReal.ofReal (2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [h_loc_2888, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_le_4222

end w_arith.Hyperbolic_1.CompactContinuity
