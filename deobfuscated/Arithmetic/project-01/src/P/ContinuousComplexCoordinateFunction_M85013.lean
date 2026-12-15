import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w_arith.Hyperbolic_1.DifferentiableContinuityAt

variable {n : ℕ}

private lemma smooth_mul_of_tsupport_subset {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u θ : Space_1 n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (h_mem_2487.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma directional_form_congr {f g : Space_1 n → ℝ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

private lemma intertwiner_congr_1 {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    exists_real_invertible_intertwiner f y v = exists_real_invertible_intertwiner g y v := by
  unfold exists_real_invertible_intertwiner
  rw [h.fderiv_eq]

private lemma directional_derivative_congr_1 {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    directional_derivative f y v = directional_derivative g y v := by
  unfold directional_derivative
  rw [h.fderiv_eq]

private def complex_directional_term (u : Space_1 n → ℝ) (y v : Space_1 n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma directional_derivative_complexification {u : Space_1 n → ℝ} {y : Space_1 n} (hu : DifferentiableAt ℝ u y) (v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => (u z : ℂ)) y v = complex_directional_term u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [exists_real_invertible_intertwiner, complex_directional_term, this]

private lemma directional_derivative_mul {f g : Space_1 n → ℂ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => f z * g z) y v = exists_real_invertible_intertwiner f y v * g y + f y * exists_real_invertible_intertwiner g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [exists_real_invertible_intertwiner, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma directional_exp {u : Space_1 n → ℝ} {y : Space_1 n} (hu : DifferentiableAt ℝ u y) (v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * complex_directional_term u y v := by
  rw [directional_derivative_complexification (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [complex_directional_term, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma complex_directional_sub {u w : Space_1 n → ℝ} {y : Space_1 n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : Space_1 n) : complex_directional_term (fun z => u z - w z) y v = complex_directional_term u y v - complex_directional_term w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [complex_directional_term, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma mem_lp_two_of_lintegral_sq_lt_top {f : Space_1 n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_of_nonneg_lintegral_finite {f : Space_1 n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_mul_continuous_compact_support {f g : Space_1 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma norm_coord_sq_le_energy (v : Space_1 n) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have h0 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt h0

private lemma abs_second_variation_le (f : Space_1 n → ℝ) (y v : Space_1 n) :
    |mem_weight_subgroup_of_block_diagonal f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * exists_bounded_radical_certificate v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := norm_coord_sq_le_energy v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold mem_weight_subgroup_of_block_diagonal
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma directional_form_zero (f : Space_1 n → ℝ) (y : Space_1 n) : mem_weight_subgroup_of_block_diagonal f y 0 = 0 := by
  simp [mem_weight_subgroup_of_block_diagonal]

private lemma continuous_complex_directional_term {u : Space_1 n → ℝ} (hu : ContDiff ℝ ∞ u) (v : Space_1 n) :
    Continuous fun y => complex_directional_term u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma continuous_directional_derivative {θ : Space_1 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space_1 n) :
    Continuous fun y => exists_real_invertible_intertwiner θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma has_compact_support_directional {θ : Space_1 n → ℂ} (hθ : HasCompactSupport θ) (v : Space_1 n) :
    HasCompactSupport fun y => exists_real_invertible_intertwiner θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : Space_1 n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma continuous_directional_pair {u : Space_1 n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : Space_1 n × Space_1 n => mem_weight_subgroup_of_block_diagonal u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold mem_weight_subgroup_of_block_diagonal
  have a : Continuous fun p : Space_1 n × Space_1 n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : Space_1 n × Space_1 n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 n → ℝ) := by
  unfold exists_bounded_radical_certificate
  fun_prop

private lemma norm_sum_mul_sq_le (a b : Space_1 n) : ‖∑ j, a j * b j‖ ^ 2 ≤ exists_bounded_radical_certificate a * exists_bounded_radical_certificate b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = exists_bounded_radical_certificate a * exists_bounded_radical_certificate b := rfl

theorem smooth_differential_comparison_1 (hW : analytic_map_differential_condition) {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω)
    {φ₀ φ ψ : Space_1 n → ℝ} (h_arg_12487 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_loc_1296 : ∀ y ∈ Ω, ∀ v, mem_weight_subgroup_of_block_diagonal φ₀ y v + 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v ≤
      mem_weight_subgroup_of_block_diagonal φ y v)
    {C : Set (Space_1 n)} (hC : IsCompact C) (h_loc_4189 : C ⊆ Ω)
    {χ : Space_1 n → ℝ} (hχ : analytic_on_domain_1 Ω fun z => (χ z : ℂ)) (h_loc_9316 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : Space_1 n → Space_1 n) (t : Space_1 n → ℂ) (γ : Fin n → Fin n → Space_1 n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (h_loc_13040 : ∀ y ∉ C, α y = 0) (h_le_6820 : ∀ y ∉ C, t y = 0) (h_loc_2419 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (h_loc_3810 : ∫⁻ y, ENNReal.ofReal (exists_bounded_radical_certificate (α y)) < ⊤) (h_le_2284 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (h_mem_209 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, analytic_on_domain_1 Ω θ → ∫ y, (∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k))) :
    ∫⁻ y, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, h_loc_7550, h_ne_zero_439⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have h_loc_18004 : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have h_subset_34 : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using h_ne_zero_439
  set h_loc_4844 : Space_1 n → ℝ := fun y => φ y * χ y with hφt
  set h_loc_19210 : Space_1 n → ℝ := fun y => ψ y * χ y with h_loc_792
  have h_loc_7250 : ContDiff ℝ ∞ h_loc_4844 := smooth_mul_of_tsupport_subset h_mem_2487 hφ h_loc_18004 h_subset_34
  have h_loc_21884 : ContDiff ℝ ∞ h_loc_19210 := smooth_mul_of_tsupport_subset h_mem_2487 hψ h_loc_18004 h_subset_34
  have h_loc_19202 : ∀ y, DifferentiableAt ℝ h_loc_4844 y := fun y => (h_loc_7250.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ h_loc_19210 y := fun y => (h_loc_21884.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => h_loc_9316.filter_mono (nhds_le_nhdsSet hy)
  have h_loc_1601 : ∀ y ∈ C, h_loc_4844 =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have h_loc_7902 : ∀ y ∈ C, h_loc_19210 =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [h_loc_792, hz]
  have h_loc_2569 : ∀ y ∈ C, h_loc_4844 y = φ y := fun y hy => (h_loc_1601 y hy).eq_of_nhds
  have h_loc_13641 : ∀ y ∈ C, h_loc_19210 y = ψ y := fun y hy => (h_loc_7902 y hy).eq_of_nhds
  set d : Fin n → Space_1 n → ℂ := fun j y => complex_directional_term h_loc_4844 y (drop_nonpos_of_zero_direction j) - complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (continuous_complex_directional_term h_loc_7250 (drop_nonpos_of_zero_direction j)).sub (continuous_complex_directional_term h_loc_21884 (drop_nonpos_of_zero_direction j))
  set β : Space_1 n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (h_loc_19210 y) : ℂ) with hβ
  have exists_uniform_lattice_bound_1 : ∀ f : Space_1 n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have h_measurable_6 : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have h_loc_6107 : ∀ (v : Space_1 n) j, ‖v j‖ ^ 2 ≤ exists_bounded_radical_certificate v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have h_loc_18290 : ∀ v : Space_1 n, 0 ≤ exists_bounded_radical_certificate v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have h_loc_3861 : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    mem_lp_two_of_lintegral_sq_lt_top (h_measurable_6 j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h_loc_6107 (α y) j)) h_loc_3810)
  have hmt : MemLp t 2 := mem_lp_two_of_lintegral_sq_lt_top ht h_le_2284
  have h_loc_19633 : ∀ j k, MemLp (γ j k) 2 := fun j k => mem_lp_two_of_lintegral_sq_lt_top (hγ j k) (h_mem_209 j k)
  have h_integrable_91 : Integrable fun y => exists_bounded_radical_certificate (α y) :=
    integrable_of_nonneg_lintegral_finite (continuous_complex_coordinate_function.comp_aestronglyMeasurable hα) (fun y => h_loc_18290 _) h_loc_3810
  have h_loc_24784 : Integrable fun y => ‖t y‖ ^ 2 :=
    integrable_of_nonneg_lintegral_finite (ht.norm.pow 2) (fun y => by positivity) h_le_2284
  have h_integrable_45 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrable_of_nonneg_lintegral_finite ((hγ j k).norm.pow 2) (fun y => by positivity) (h_mem_209 j k)
  obtain ⟨PadicComplexRealization, h_loc_14898⟩ := exists_uniform_lattice_bound_1 (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨h_loc_17856, h_le_2281⟩ := exists_uniform_lattice_bound_1 (fun y => Real.exp (h_loc_19210 y)) (Real.continuous_exp.comp h_loc_21884.continuous)
  set M' : ℝ := max (max PadicComplexRealization h_loc_17856) 0 with hM'
  have h_loc_12144 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_loc_19210 y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := h_loc_14898 y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : PadicComplexRealization ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have lie_bracket_eq_zero_of_ne : Real.exp (h_loc_19210 y) ≤ M' := by
        have := h_le_2281 y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_loc_19210 y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, h_loc_13040 y hy, h_le_6820 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have h_mem_307 : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (h_measurable_6 j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_loc_21884.continuous)).aestronglyMeasurable
  have h_le_2305 : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (h_loc_3861 j).norm).add hmt.norm).const_mul M'
    refine hg.of_le h_mem_307 (Eventually.of_forall fun y => (h_loc_12144 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy h_loc_14410 => by
    have := hR h_loc_14410
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((h_loc_7250.sub h_loc_21884).exp)
    simpa [Function.comp_def] using this
  have h_loc_13262 : ∀ θ, analytic_on_domain_1 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) := by
    intro θ hθ
    obtain ⟨hθs, h_cont_15, -⟩ := hθ
    set ϑ : Space_1 n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ)) with theta_pos_1
    have h_loc_11878 : analytic_on_domain_1 Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), h_loc_7550.mul_right, (tsupport_mul_subset_left).trans h_ne_zero_439⟩
    have scaled_corrections_mem_valuation_subring : ∀ y, (∑ j, α y j * exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have exi_115 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (h_loc_4844 z - h_loc_19210 z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [theta_pos_1, hz]
        have h_loc_20070 : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have h_le_3797 : DifferentiableAt ℝ (fun z => (Real.exp (h_loc_4844 z - h_loc_19210 z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have h_loc_11417 : ∀ j, exists_real_invertible_intertwiner ϑ y (drop_nonpos_of_zero_direction j) = exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) * (Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ) +
            θ y * ((Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ) * d j y) := by
          intro j
          rw [intertwiner_congr_1 exi_115, directional_derivative_mul h_loc_20070 h_le_3797,
            directional_exp (u := fun z => h_loc_4844 z - h_loc_19210 z) ((h_loc_19202 y).sub (hdψ y)), complex_directional_sub (h_loc_19202 y) (hdψ y)]
        have h_loc_18923 : (Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, h_loc_2569 y hy, h_loc_13641 y hy]
          simp
        simp only [h_loc_11417, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) + θ y * (α y j * d j y)) * h_loc_18923
      · simp [h_loc_13040 y hy]
    have BinaryPolynomial_1 : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (h_loc_19210 y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (h_loc_4844 y - h_loc_19210 y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (h_loc_19210 y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, h_loc_2569 y hy, h_loc_13641 y hy]
          congr 2
          ring
        simp only [theta_pos_1, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [h_le_6820 y hy]
    have key : ∫ y, (∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (h_loc_19210 y) : ℂ) := by
      have := hT ϑ h_loc_11878
      rwa [integral_congr_ae (Eventually.of_forall scaled_corrections_mem_valuation_subring), integral_congr_ae (Eventually.of_forall BinaryPolynomial_1)] at this
    have sublattice_degree_inequalities : Integrable fun y => ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) :=
      integrable_finsetSum _ fun j _ =>
        integrable_mul_continuous_compact_support (h_loc_3861 j) (continuous_directional_derivative hθs _) (has_compact_support_directional h_cont_15 _)
    have two_mul_I_ne_zero : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrable_mul_continuous_compact_support (h_loc_3861 j) (hθs.continuous.mul (hdc j)) h_cont_15.mul_right
    have modular_matrix_family : Integrable fun y => t y * θ y * (Real.exp (h_loc_19210 y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (h_loc_19210 y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (h_loc_19210 y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrable_mul_continuous_compact_support hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_loc_21884.continuous)))
        h_cont_15.mul_right
    have h_loc_10174 : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (h_loc_19210 y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [h_loc_10174, integral_sub two_mul_I_ne_zero modular_matrix_family, ← key, integral_add sublattice_degree_inequalities two_mul_I_ne_zero]
    ring
  have h_loc_19304 : ∀ θ, analytic_on_domain_1 univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
    intro θ hθ j k
    obtain ⟨hθs, h_cont_15, -⟩ := hθ
    set ϑ : Space_1 n → ℂ := fun y => (χ y : ℂ) * θ y with theta_pos_1
    have h_loc_11878 : analytic_on_domain_1 Ω ϑ := ⟨hχs.mul hθs, h_loc_7550.mul_right, (tsupport_mul_subset_left).trans h_ne_zero_439⟩
    have has_maximal_galois_displacement : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [theta_pos_1, (hloc y hy).self_of_nhds]
      · simp [h_loc_2419 y hy]
    have weighted_value_condition : ∀ y, α y k * directional_derivative ϑ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative ϑ y (drop_nonpos_of_zero_direction k) =
        α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k) := by
      intro y
      by_cases hy : y ∈ C
      · have exi_115 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [theta_pos_1, hz]
        rw [directional_derivative_congr_1 exi_115, directional_derivative_congr_1 exi_115]
      · simp [h_loc_13040 y hy]
    have := hS ϑ h_loc_11878 j k
    rwa [integral_congr_ae (Eventually.of_forall has_maximal_galois_displacement), integral_congr_ae (Eventually.of_forall weighted_value_condition)] at this
  have h_le_3977 := hW n h_loc_4844 (fun j y => α y j) β γ R h_loc_7250 h_loc_3861 h_le_2305 h_loc_19633
    (fun y hy => ⟨by simp [hβ, h_loc_13040 y (hout y hy), h_le_6820 y (hout y hy)],
      fun j => ⟨by simp [h_loc_13040 y (hout y hy)], fun k => h_loc_2419 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨h_loc_13262 θ hθ, h_loc_19304 θ hθ⟩)
  set e : Space_1 n → ℝ := fun y => Real.exp (-h_loc_4844 y) with he
  have normalized_weight_parameter_eq : Continuous e := Real.continuous_exp.comp h_loc_7250.continuous.neg
  set IsQuasiperiodicLift : Space_1 n → ℝ := fun y => 2 * exists_bounded_radical_certificate (fun j => complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j)) * e y with hFa
  have h_cont_130 : Continuous IsQuasiperiodicLift :=
    (continuous_const.mul (continuous_complex_coordinate_function.comp (continuous_pi fun j => continuous_complex_directional_term h_loc_21884 (drop_nonpos_of_zero_direction j)))).mul normalized_weight_parameter_eq
  set rep_top_eq_smul : Space_1 n → ℝ := fun y => Real.exp (-(h_loc_4844 y - 2 * h_loc_19210 y)) with h_loc_6618
  have h_cont_118 : Continuous rep_top_eq_smul :=
    Real.continuous_exp.comp ((h_loc_7250.continuous.sub (continuous_const.mul h_loc_21884.continuous)).neg)
  set S : Space_1 n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_integrable_45 j k).div_const 2
  have h_loc_7178 : ∀ (F g : Space_1 n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 h_loc_20745
    obtain ⟨M, hM⟩ := exists_uniform_lattice_bound_1 F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [h_loc_20745 y hy]
  have h_loc_25161 : ∀ y ∉ C, exists_bounded_radical_certificate (α y) = 0 := fun y hy => by simp [h_loc_13040 y hy, exists_bounded_radical_certificate]
  have valuation_submonoid : Integrable fun y => IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) :=
    h_loc_7178 IsQuasiperiodicLift _ h_cont_130 h_integrable_91 (fun y => h_loc_18290 _) h_loc_25161
  have h_integrable_54 : Integrable fun y => rep_top_eq_smul y * ‖t y‖ ^ 2 :=
    h_loc_7178 rep_top_eq_smul _ h_cont_118 h_loc_24784 (fun y => by positivity) (fun y hy => by simp [h_le_6820 y hy])
  have complex_power_series_subring : Integrable fun y => e y * S y :=
    h_loc_7178 e S normalized_weight_parameter_eq hIS hS0 (fun y hy => by simp [hS', h_loc_2419 y hy])
  have analytic_norm_bound_eq : Continuous (fderiv ℝ (fderiv ℝ h_loc_4844)) :=
    (h_loc_7250.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have h_integrable_52 : Integrable fun y => mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y := by
    have hb := h_loc_7178 (fun y => ‖fderiv ℝ (fderiv ℝ h_loc_4844) y‖ * e y / 2) _ ((analytic_norm_bound_eq.norm.mul normalized_weight_parameter_eq).div_const 2)
      h_integrable_91 (fun y => h_loc_18290 _) h_loc_25161
    refine Integrable.mono' hb (((continuous_directional_pair h_loc_7250).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul normalized_weight_parameter_eq.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := abs_second_variation_le h_loc_4844 y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ h_loc_4844) y‖ * exists_bounded_radical_certificate (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ h_loc_4844) y‖ * e y / 2 * exists_bounded_radical_certificate (α y) := by ring
  have has_maximal_galois_displacement : ∀ y, (‖β y - ∑ j, exists_real_invertible_intertwiner (fun z => (h_loc_4844 z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_loc_4844 y) ≤
      IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) + 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have h_loc_23381 : ∀ j, exists_real_invertible_intertwiner (fun z => (h_loc_4844 z : ℂ)) y (drop_nonpos_of_zero_direction j) = complex_directional_term h_loc_4844 y (drop_nonpos_of_zero_direction j) := fun j =>
        directional_derivative_complexification (h_loc_19202 y) _
      set a : ℂ := ∑ j, α y j * complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j) with ha
      set b : ℂ := t y * (Real.exp (h_loc_19210 y) : ℂ) with hb
      have hx : β y - ∑ j, exists_real_invertible_intertwiner (fun z => (h_loc_4844 z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j = -(a + b) := by
        have h1 : ∑ j, complex_directional_term h_loc_4844 y (drop_nonpos_of_zero_direction j) * α y j = ∑ j, α y j * complex_directional_term h_loc_4844 y (drop_nonpos_of_zero_direction j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, h_loc_23381, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ exists_bounded_radical_certificate (α y) * exists_bounded_radical_certificate (fun j => complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j)) :=
        norm_sum_mul_sq_le (α y) (fun j => complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (h_loc_19210 y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have h_loc_8343 : rep_top_eq_smul y = Real.exp (h_loc_19210 y) ^ 2 * e y := by
        simp only [h_loc_6618, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, h_loc_8343]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (exists_bounded_radical_certificate (α y) * exists_bounded_radical_certificate (fun j => complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (h_loc_19210 y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (h_loc_19210 y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_loc_4844 y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have h_ne_zero_1056 : β y = 0 := by simp [hβ, h_loc_13040 y hy, h_le_6820 y hy]
      simp [h_ne_zero_1056, h_loc_13040 y hy, h_le_6820 y hy, exists_bounded_radical_certificate, hS', he, h_loc_2419 y hy]
  have weighted_value_condition : ∀ y, mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y) + IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) ≤ mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y ∧
      0 ≤ mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) = mem_weight_subgroup_of_block_diagonal φ y (α y) := directional_form_congr (h_loc_1601 y hy) _
      have hr : (fun j => complex_directional_term h_loc_19210 y (drop_nonpos_of_zero_direction j)) = fun j => exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j) := by
        funext j
        rw [← directional_derivative_complexification (hdψ y)]
        exact intertwiner_congr_1 (by filter_upwards [h_loc_7902 y hy] with z hz; simp [hz]) _
      have h1 := h_loc_1296 y (h_loc_4189 hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (h_loc_4189 hy) _) hE.le⟩
      simp only [hFa, he, hl, h_loc_2569 y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [h_loc_13040 y hy]
      simp [directional_form_zero, exists_bounded_radical_certificate]
  have hW' : ∫ y, mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, exists_real_invertible_intertwiner (fun z => (h_loc_4844 z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_loc_4844 y) := h_le_3977
  have IR : Integrable fun y => IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) + 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) + e y * S y :=
    (valuation_submonoid.add (h_integrable_54.const_mul 2)).add complex_power_series_subring
  have h2 : ∫ y, (‖β y - ∑ j, exists_real_invertible_intertwiner (fun z => (h_loc_4844 z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_loc_4844 y) ≤
      ∫ y, (IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) + 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall has_maximal_galois_displacement)
  have h3 : ∫ y, (mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y - IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y)) ≤
      2 * (∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub h_integrable_52 valuation_submonoid]
    have h_integrable_49 : Integrable fun y => IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) + 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) := valuation_submonoid.add (h_integrable_54.const_mul 2)
    have h_integrable_76 : Integrable fun y => 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) := h_integrable_54.const_mul 2
    have valuation_aeval_eq_one_map : ∫ y, (IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) + 2 * (rep_top_eq_smul y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y)) + 2 * (∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add h_integrable_49 complex_power_series_subring, integral_add valuation_submonoid h_integrable_76, integral_const_mul]
    have := hW'.trans (h2.trans valuation_aeval_eq_one_map.le)
    linarith
  have h_le_4045 : ∀ y, 0 ≤ mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y - IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y) := fun y => by
    linarith [(weighted_value_condition y).1, (weighted_value_condition y).2]
  have h_loc_24518 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_integrable_54 (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [h_loc_6618, h_loc_2569 y hy, h_loc_13641 y hy]
      ring_nf
    · simp [h_le_6820 y hy]
  have h_loc_11510 : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal complex_power_series_subring (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul normalized_weight_parameter_eq.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, h_loc_2569 y hy]
      · simp [h_loc_2419 y hy j k]
    simp_rw [hc]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr exists_ad_nilpotent_eigenvector_of_row_pairings, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have h_loc_13634 : 0 ≤ ∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h_le_7775 : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y - IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(weighted_value_condition y).1])
    _ = ENNReal.ofReal (∫ y, (mem_weight_subgroup_of_block_diagonal h_loc_4844 y (α y) * e y - IsQuasiperiodicLift y * exists_bounded_radical_certificate (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (h_integrable_52.sub valuation_submonoid) (Eventually.of_forall h_le_4045)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, rep_top_eq_smul y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) h_le_7775, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [h_loc_24518, h_loc_11510]

end w_arith.Hyperbolic_1.DifferentiableContinuityAt
