module

public import P.AbsLeOfLipschitzOn_M30461

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem continuous_vertical_translate (G : ℝ → ℝ) (t : ℝ) :
    Continuous (fun σ : ℝ => complex_kernel_2 G σ t) := by
  unfold complex_kernel_2
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    fun_prop
  · simp only [Set.indicator_of_notMem ht]
    exact continuous_const

theorem norm_transform_le_of_lipschitz (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) : ‖complex_kernel_2 G σ t‖ ≤ |G 0| + L * |t| := by
  have h0 : 0 ≤ |G 0| + L * |t| := by positivity
  unfold complex_kernel_2
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have twisted_real_part_cosine_bound : (-(σ : ℂ) * (t : ℂ)).re = -σ * t := by simp
    rw [twisted_real_part_cosine_bound]
    have ht' : 0 < t := ht
    have h1 : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := abs_le_of_lipschitz_on hG ht'.le
    rw [abs_of_pos ht']
    calc |G t| * Real.exp (-σ * t) ≤ |G t| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |G 0| + L * t := by linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact h0

theorem kernel_convolution_integrable (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ u : ℝ, complex_kernel_2 G σ (T - u) * complex_kernel_1 u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, complex_kernel_2 G 0 (T - u) * complex_kernel_1 u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (|G 0| + L * |T|) * ‖complex_kernel_1 u‖ + L * (|u| * ‖complex_kernel_1 u‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((integrable_damped_transform hG hσ).comp_sub_left T).aestronglyMeasurable.mul
      integrable_complex_kernel.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall (fun u => ?_)
    rw [norm_mul]
    have h1 := norm_transform_le_of_lipschitz hG (le_of_lt hσ) (T - u)
    have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
    have h3 : 0 ≤ ‖complex_kernel_1 u‖ := norm_nonneg _
    have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  · exact (integrable_complex_kernel.norm.const_mul _).add
      (integrable_abs_mul_kernel_norm.const_mul _)
  · refine Eventually.of_forall (fun u => ?_)
    exact (((continuous_vertical_translate G (T - u)).tendsto 0).mono_left
      nhdsWithin_le_nhds).mul_const _

theorem fourier_kernel_representation (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ ξ : ℝ, complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I))) := by
  set K : Set ℂ := (fun z : ℝ × ℝ => (z.1 : ℂ) + 2 * π * z.2 * Complex.I) ''
    (Set.Icc 0 1 ×ˢ tsupport complex_test_function) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod has_compact_support_test_function).image (by fun_prop)
  have hKs : K ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz.1.1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKs)
  have h_loc_17868 : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun ξ : ℝ => F (σ + 2 * π * ξ * Complex.I)) :=
    fun σ hσ => hF.comp_continuous (by fun_prop) (fun ξ => by simpa using hσ)
  have hint : Integrable (fun ξ : ℝ => B * ‖complex_test_function ξ‖) :=
    schwartz_test_function_1.integrable.norm.const_mul B
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖complex_test_function ξ‖)
    ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((continuous_complex_test_function.mul (by fun_prop)).mul
      (h_loc_17868 σ (le_of_lt hσ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    refine Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have he : (2 * π * (T * ξ) * Complex.I : ℂ).re = 0 := by simp
    rw [he, Real.exp_zero, mul_one]
    by_cases hξ : ξ ∈ tsupport complex_test_function
    · have hm : (σ : ℂ) + 2 * π * ξ * Complex.I ∈ K :=
        ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ hm) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hξ]
      simp
  · refine Eventually.of_forall (fun ξ => ?_)
    refine Tendsto.const_mul _ ?_
    have hmem : ((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I ∈ {s : ℂ | 0 ≤ s.re} := by simp
    have hc := (hF _ hmem).tendsto
    have is_unit_of_matrix_base_change : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * ξ * Complex.I) (𝓝[>] 0)
        (𝓝[{s : ℂ | 0 ≤ s.re}] (((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
    have h := hc.comp is_unit_of_matrix_base_change
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h

theorem kernel_convolution_identity (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (h_loc_23120 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) (T : ℝ) :
    ∫ u : ℝ, complex_kernel_2 G 0 (T - u) * complex_kernel_1 u =
      ∫ ξ : ℝ, complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I) := by
  refine tendsto_nhds_unique (kernel_convolution_integrable hG T) ?_
  refine (fourier_kernel_representation hF T).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (laplace_convolution_eq hG h_loc_23120 hσ T).symm

theorem fourier_integral_tendsto_zero (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ => ∫ ξ : ℝ, complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
      F (2 * π * ξ * Complex.I)) atTop (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ => complex_test_function ξ * F (2 * π * ξ * Complex.I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr (fun T => ?_)
  simp only [Function.comp_apply]
  congr 1
  funext ξ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

end com_125
