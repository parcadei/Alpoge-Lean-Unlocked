import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace core_existence_holds

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1 domain_condition)

theorem exists_smooth_cutoff_ball {n : ℕ} {K O : Set (Space_1 n)} (hK : IsCompact K) (hO : IsOpen O) (h_loc_11628 : K ⊆ O) :
    ∃ ζ : Space_1 n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, h_mem_1405⟩ := hK.exists_cthickening_subset_open hO h_loc_11628
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, eq_zero_of_rat_mul_integral, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Space_1 n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (eq_zero_of_rat_mul_integral x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans h_mem_1405, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem derivatives_eq_zero_of_eventually_const {n : ℕ} {g : Space_1 n → ℂ} {y : Space_1 n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : Space_1 n) : exists_real_invertible_intertwiner g y v = 0 ∧ directional_derivative g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [Hyperbolic_1.exists_real_invertible_intertwiner, Hyperbolic_1.directional_derivative, hf]

theorem intertwiner_continuous_compact_support (hF : DirectionalDerivativeIdentities) {n : ℕ} {g : Space_1 n → ℂ} (hg : ContDiff ℝ ∞ g)
    (mem_bot_of_is_algebraic : HasCompactSupport g) (v : Space_1 n) :
    Continuous (fun y => exists_real_invertible_intertwiner g y v) ∧ HasCompactSupport (fun y => exists_real_invertible_intertwiner g y v) ∧
      Continuous (fun y => directional_derivative g y v) ∧ HasCompactSupport (fun y => directional_derivative g y v) := by
  have hs : ∀ y, y ∉ tsupport g → exists_real_invertible_intertwiner g y v = 0 ∧ directional_derivative g y v = 0 := fun y hy =>
    derivatives_eq_zero_of_eventually_const ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    mem_bot_of_is_algebraic.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    mem_bot_of_is_algebraic.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem is_algebraic_of_forall_valuation_subrings {n : ℕ} {f g : Space_1 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (mem_bot_of_is_algebraic : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport mem_bot_of_is_algebraic (p := 2))

theorem mem_lp_mul_compact_support_1 {n : ℕ} {f g : Space_1 n → ℂ} (hg : Continuous g) (mem_bot_of_is_algebraic : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport mem_bot_of_is_algebraic volume).fun_mul hf

theorem prime_specialization_of_uniformizer (exists_map_of_projective_relations : NormalLevelSubgroup) (hW : analytic_coordinate_condition_16) : integrable_derivation_defect_integral_nonpos := by
  intro n O φ τ α b hO hφ hτ hα hb h_loc_17973 height_ratio_le
  obtain ⟨h_mem_2368, h_loc_6168, h_loc_25075, h_le_4907⟩ := hτ
  obtain ⟨ζ, h_loc_18158, h_loc_18873, h_mem_2122, hζ1⟩ := exists_smooth_cutoff_ball h_loc_6168 hO h_loc_25075
  obtain ⟨ζ', h_loc_21924, h_arg_7302, h_arg_11748, h_arg_3914⟩ := exists_smooth_cutoff_ball h_loc_18873 hO h_mem_2122
  have hF := exists_map_of_projective_relations.first
  have hS := exists_map_of_projective_relations.second
  set h_loc_17181 : Space_1 n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with h_arg_9853
  have h_loc_10642 : ContDiff ℝ ∞ h_loc_17181 := Complex.ofRealCLM.contDiff.comp h_loc_18158
  have h_loc_2811 : HasCompactSupport h_loc_17181 := h_loc_18873.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, exists_real_invertible_intertwiner h_loc_17181 y v = 0 ∧ directional_derivative h_loc_17181 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => derivatives_eq_zero_of_eventually_const (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [h_arg_9853, hz]) v⟩
  have combine_arithmetic_bounds : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, exists_real_invertible_intertwiner h_loc_17181 y v = 0 ∧ directional_derivative h_loc_17181 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => derivatives_eq_zero_of_eventually_const (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [h_arg_9853, hz]) v⟩
  set h_loc_4844 : Space_1 n → ℝ := fun y => ζ' y * φ y with h_arg_4018
  have hφt : ContDiff ℝ ∞ h_loc_4844 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact h_loc_21924.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : h_loc_4844 =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (h_arg_11748 h)).mono fun z hz => by
          simp [h_arg_4018, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have h_mem_860 : ∀ y ∈ tsupport ζ, h_loc_4844 =ᶠ[𝓝 y] φ := fun y hy =>
    (h_arg_3914 y hy).mono fun z hz => by simp [h_arg_4018, hz]
  set h_loc_5895 := O.indicator α with h_arg_8195
  set unit_subspace := O.indicator b with h_arg_10845
  have h_loc_22788 : MemLp h_loc_5895 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp unit_subspace 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have h_loc_11597 : ∀ j, MemLp (fun y => h_loc_5895 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' h_loc_22788
  set c : Fin n → Space_1 n → ℂ := fun j y => (Real.exp (-h_loc_4844 y) : ℂ) * exists_real_invertible_intertwiner h_loc_17181 y (drop_nonpos_of_zero_direction j) with h_arg_3144
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := intertwiner_continuous_compact_support hF h_loc_10642 h_loc_2811 (drop_nonpos_of_zero_direction j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set h_loc_4904 : Space_1 n → Space_1 n := fun y => h_loc_17181 y • h_loc_5895 y with h_arg_3594
  set evaluate_at : Space_1 n → ℂ := fun y => h_loc_17181 y * unit_subspace y + ∑ j, c j y * h_loc_5895 y j with h_arg_1446
  set γ : Fin n → Fin n → Space_1 n → ℂ :=
    fun j k y => directional_derivative h_loc_17181 y (drop_nonpos_of_zero_direction j) * h_loc_5895 y k - directional_derivative h_loc_17181 y (drop_nonpos_of_zero_direction k) * h_loc_5895 y j with h_arg_2565
  have hαt : MemLp h_loc_4904 2 := (h_loc_10642.continuous.memLp_top_of_hasCompactSupport h_loc_2811 volume).smul h_loc_22788
  have h_loc_1209 : ∀ j, MemLp (fun y => h_loc_4904 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp evaluate_at 2 := (mem_lp_mul_compact_support_1 h_loc_10642.continuous h_loc_2811 hbO).add
    (memLp_finsetSum _ fun j _ => mem_lp_mul_compact_support_1 (hc j).1 (hc j).2 (h_loc_11597 j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := intertwiner_continuous_compact_support hF h_loc_10642 h_loc_2811 (drop_nonpos_of_zero_direction j)
    obtain ⟨-, -, val_151, valuation_condition_of_analytic_hypotheses⟩ := intertwiner_continuous_compact_support hF h_loc_10642 h_loc_2811 (drop_nonpos_of_zero_direction k)
    exact (mem_lp_mul_compact_support_1 hj1 hj2 (h_loc_11597 k)).sub (mem_lp_mul_compact_support_1 val_151 valuation_condition_of_analytic_hypotheses (h_loc_11597 j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := h_loc_18873.isBounded.subset_closedBall 0
  have h_loc_360 : ∀ y : Space_1 n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have h_subset_124 : tsupport h_loc_17181 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have h_loc_15229 : chart_coefficient_condition univ h_loc_4904 γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : Space_1 n → ℂ := fun z => θ z * h_loc_17181 z with h_arg_14695
    have hψ : analytic_on_domain_1 O ψ :=
      (hS.parts n O θ h_loc_17181 (drop_nonpos_of_zero_direction j) hO hθ.1.contDiffOn ⟨h_loc_10642, h_loc_2811, h_subset_124.trans h_mem_2122⟩).1
    have hc0 := h_loc_17973 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, directional_derivative ψ y v = θ y * directional_derivative h_loc_17181 y v + directional_derivative θ y v * h_loc_17181 y := fun y v =>
      (hF.ring n θ h_loc_17181 y v (hθ.1.differentiable (by simp) y)
        (h_loc_10642.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * directional_derivative ψ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative ψ y (drop_nonpos_of_zero_direction k)) y
        = γ j k y * θ y + (h_loc_4904 y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_4904 y j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [h_arg_2565, h_arg_3594, h_arg_8195, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [h_arg_2565, h_arg_3594, h_arg_8195, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := is_algebraic_of_forall_valuation_subrings (hγ j k) hθ.1.continuous hθ.2.1
    have norm_inv_two_mul_i_le_one : Integrable (fun y => h_loc_4904 y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_4904 y j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := intertwiner_continuous_compact_support hF hθ.1 hθ.2.1 (drop_nonpos_of_zero_direction j)
      obtain ⟨-, -, val_151, valuation_condition_of_analytic_hypotheses⟩ := intertwiner_continuous_compact_support hF hθ.1 hθ.2.1 (drop_nonpos_of_zero_direction k)
      exact (is_algebraic_of_forall_valuation_subrings (h_loc_1209 k) hj1 hj2).sub (is_algebraic_of_forall_valuation_subrings (h_loc_1209 j) val_151 valuation_condition_of_analytic_hypotheses)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 norm_inv_two_mul_i_le_one] at hc0
    linear_combination hc0
  have h_loc_16767 : local_differential_condition univ (fun y => Real.exp (-h_loc_4844 y) • h_loc_4904 y) evaluate_at := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : Space_1 n → ℂ := fun z => θ z * h_loc_17181 z with h_arg_14695
    have hψ : analytic_on_domain_1 O ψ :=
      (hS.parts n O θ h_loc_17181 0 hO hθ.1.contDiffOn ⟨h_loc_10642, h_loc_2811, h_subset_124.trans h_mem_2122⟩).1
    have has_matrix_derivative_at_ratio := height_ratio_le ψ hψ
    have hdψ : ∀ y v, exists_real_invertible_intertwiner ψ y v = θ y * exists_real_invertible_intertwiner h_loc_17181 y v + exists_real_invertible_intertwiner θ y v * h_loc_17181 y := fun y v =>
      (hF.ring n θ h_loc_17181 y v (hθ.1.differentiable (by simp) y)
        (h_loc_10642.differentiable (by simp) y)).2.2.2.2.1
    set S : Space_1 n → ℂ := fun y => ∑ j, h_loc_5895 y j * (c j y * θ y) with h_arg_6805
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = unit_subspace y * (h_loc_17181 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, h_arg_10845, indicator_of_mem hy, h_arg_14695]
        ring
      · rw [indicator_of_notMem hy, h_arg_10845, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * exists_real_invertible_intertwiner ψ y (drop_nonpos_of_zero_direction j)) y
        = (∑ j, (Real.exp (-h_loc_4844 y) • h_loc_4904 y) j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : h_loc_4844 y = φ y := (h_mem_860 y hz).self_of_nhds
          simp only [h_arg_6805, h_arg_3144, h_arg_3594, h_arg_8195, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : h_loc_17181 y = 0 := by simp [h_arg_9853, h1]
          simp only [h_arg_6805, h_arg_3144, h_arg_3594, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [h_arg_6805, h_arg_3594, h_arg_8195, indicator_of_notMem hy]
    have h_loc_21745 : ∀ y, evaluate_at y * θ y = unit_subspace y * (h_loc_17181 y * θ y) + S y := by
      intro y
      simp only [h_arg_1446, h_arg_6805, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have h_loc_9411 : Integrable (fun y => unit_subspace y * (h_loc_17181 y * θ y)) :=
      is_algebraic_of_forall_valuation_subrings hbO (h_loc_10642.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have coefficient_ring_hom_1 : Integrable S := integrable_finsetSum _ fun j _ =>
      is_algebraic_of_forall_valuation_subrings (h_loc_11597 j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have h_loc_19458 : Integrable (fun y => ∑ j, (Real.exp (-h_loc_4844 y) • h_loc_4904 y) j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := intertwiner_continuous_compact_support hF hθ.1 hθ.2.1 (drop_nonpos_of_zero_direction j)
        have hg : Continuous (fun y => ((Real.exp (-h_loc_4844 y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (is_algebraic_of_forall_valuation_subrings (g := fun y => ((Real.exp (-h_loc_4844 y) : ℝ) : ℂ) * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) (h_loc_1209 j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [h_loc_21745]
    rw [integral_add h_loc_9411 coefficient_ring_hom_1]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at has_matrix_derivative_at_ratio
    simp only [hP, hQ] at has_matrix_derivative_at_ratio
    rw [integral_add h_loc_19458 coefficient_ring_hom_1] at has_matrix_derivative_at_ratio
    linear_combination has_matrix_derivative_at_ratio
  have noe_100 : ∀ y, R < ‖y‖ → h_loc_4904 y = 0 ∧ evaluate_at y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (h_loc_360 y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [h_arg_3594, h_arg_9853, h.1]
    · have h3 : h_loc_17181 y = 0 := by simp [h_arg_9853, h.1]
      simp only [h_arg_1446, h_arg_3144,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [h_arg_2565, (h.2 _).2]
  have h_mem_816 : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := combine_arithmetic_bounds y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [h_arg_2565, (h.2 _).2]
  have hW' := hW n h_loc_4844 τ h_loc_4904 evaluate_at γ R hφt h_mem_2368 h_le_4907 hαt hbt hγ noe_100 h_mem_816 h_loc_15229 h_loc_16767
  have heq : ∀ y, local_derivation_defect τ h_loc_4844 y (h_loc_4904 y) (evaluate_at y) = local_derivation_defect τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := combine_arithmetic_bounds y hy
      have h_mem_1530 : y ∈ O := h_loc_25075 hy
      have ha : h_loc_4904 y = α y := by simp [h_arg_3594, h_arg_9853, h1, h_arg_8195, indicator_of_mem h_mem_1530]
      have hb' : evaluate_at y = b y := by
        have h3 : h_loc_17181 y = 1 := by simp [h_arg_9853, h1]
        simp only [h_arg_1446, h_arg_3144, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, h_arg_10845, indicator_of_mem h_mem_1530]
      rw [ha, hb']
      have h_ne_zero_623 : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.real_function_family_condition n τ τ h_loc_4844 φ y (α y) (b y)).1 EventuallyEq.rfl (h_mem_860 y h_ne_zero_623)
    · rw [(hS.real_function_family_condition n τ τ h_loc_4844 h_loc_4844 y (h_loc_4904 y) (evaluate_at y)).2 hy,
        (hS.real_function_family_condition n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, local_derivation_defect τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.real_function_family_condition n τ τ φ φ y (α y) (b y)).2 fun h => hy (h_loc_25075 h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end core_existence_holds


theorem core_existence_holds : differentiability_of_normal_level_coordinates := by
  exact w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.core_existence_holds.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
