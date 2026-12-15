import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.FiberIntegralPerturbationBound_M50942
import P.HyperbolicBoundNonneg_M39666
import P.ContinuousHermitianPotential_M11782
import P.EvalSmulOfHomogeneousTernary_M64129

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1.CircleIntegrals (fiber_integral_perturbation_bound fiber_integral_smul)
open w_arith.Hyperbolic_1.AnalyticNeighborhood (growth_bound_mono analytic_frame_mono smooth_homogeneous_family_mono trace_denominator_estimate lattice_weight_sum_nonneg_1
  analytic_family_on_closed_ball)
open w_arith.Hyperbolic_1.AnalyticMatrixMaps (pairing_sum_le_neg_log)
open w_arith.Hyperbolic_1.Log_1.AnalyticPairBounds (analytic_family_mono analytic_growth_bound_apply analytic_on_coordinate_binop deriv_smul_at_zero_1
  analytic_bound_smul)

theorem lifting_principle_holds : lifting_principle := by
  intro _ h_arg_10657 h_loc_12706 h_loc_18719 h_loc_23042 h_arg_11136 h_arg_12580 h_loc_6447 formHeight_1 h_loc_5310 h_loc_21843 map_product_le_add_degree_1 h_arg_10336 N n C δ φ hδ hsup
  have hφ : field_point_condition φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_loc_21843 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have h_le_1702 : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨automorphy_factor_submodule, h_loc_13634⟩ := h_loc_23042 N n C.toCone T
  obtain ⟨PeriodUniformization, h_loc_8922⟩ := h_loc_5310 N n C.toPair (max T automorphy_factor_submodule)
  obtain ⟨FiniteComparisonData, h_le_1198⟩ := hA₀ PeriodUniformization
  obtain ⟨ρ, hρ, h_le_4594, hT₄⟩ := map_product_le_add_degree_1 N n C.toPair (max PeriodUniformization FiniteComparisonData)
  obtain ⟨h_loc_6573, h_mem_315⟩ := h_arg_12580 N (max (max automorphy_factor_submodule (N * automorphy_factor_submodule)) h_le_4594)
  set lie_congruence_specialization := max (max (max automorphy_factor_submodule PeriodUniformization) h_le_4594) h_loc_6573 with h_loc_8028
  have h_le_5146 : automorphy_factor_submodule ≤ lie_congruence_specialization := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have h_le_301 : PeriodUniformization ≤ lie_congruence_specialization := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h_le_5255 : h_le_4594 ≤ lie_congruence_specialization := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_5913 : h_loc_6573 ≤ lie_congruence_specialization := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_arg_8028
  have complex_coordinates : 0 < η' := by positivity
  have exi_115 := ((h_arg_10336 N n C δ φ ρ lie_congruence_specialization hφ hρ η' complex_coordinates).and (h_arg_11136 N n C.toCone ρ lie_congruence_specialization hρ η' complex_coordinates)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_le_329⟩, hs⟩ := exi_115.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v h_loc_8274 h_loc_24831 hadm hvol hmax
  obtain ⟨h_loc_230, M', parameter_pos_1, dimension_eq, h_loc_20819, smo_100⟩ := h_loc_13634 X B M h_loc_24831
  set X₁ : ℂ → Space_1 N := fun z => exp (h_loc_230 z) • X z with hX₁
  obtain ⟨L', hL'⟩ := h_loc_8922 X c L h_loc_230 B M B M' (analytic_family_mono h_loc_8274 (le_max_left _ _)) parameter_pos_1
    (analytic_frame_mono h_loc_24831 (le_max_left _ _)) (analytic_frame_mono dimension_eq (le_max_right _ _))
  have h_loc_2332 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_loc_24831.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension := fun z hz => (h_loc_24831.1 z hz).1.1
  have h_analytic_12 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := dimension_eq.2.1.1
  have h_mem_137 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.homogeneous_system_of_integral_extension := fun z hz => (dimension_eq.1 z hz).1.1
  obtain ⟨h_arg_13881, h_arg_11741, h_arg_5701⟩ := AnalyticPairBounds.analytic_bound_of_differential_exactness formHeight_1 h_loc_12706 h_loc_18719 h_loc_6447 C (δ := δ) hφ h_loc_2332
    (e := fun z => exp (h_loc_230 z)) (fun z hz => (parameter_pos_1 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_loc_21803 : C.BoundedAdjointLattice x X₁ := h_arg_13881 x ⟨c₀, hc₀⟩
  have h_mem_2536 : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.paired_bounds_of_parity_reduction := h_loc_21803.1.2
  have h_le_3016 : C.local_exponent_sum_sub_correction δ φ ε X ≤ C.local_exponent_sum_sub_correction δ φ ε X₁ := by
    simp only [ConeMatrixWitness.local_exponent_sum_sub_correction]
    have h3 : measurable_fiber_integral_sum (X₁ 0) (deriv X₁ 0) = measurable_fiber_integral_sum (X 0) (deriv X 0) := h_arg_5701
    have h2 : C.complex_curve_bound δ φ X₁ = C.complex_curve_bound δ φ X := h_arg_11741
    rw [h3, h2]
    nlinarith [smo_100, hε]
  have h_le_3456 : ∀ Y, C.BoundedAdjointLattice x Y → C.local_exponent_sum_sub_correction δ φ ε Y ≤ C.local_exponent_sum_sub_correction δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_le_1937, h_loc_14671, h_le_3715, hbF⟩ := h_le_1198 X₁ c L' hL' h_loc_20819
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_le_1937.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → Space_1 N := fun j z => coordinate_representation_binop C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => analytic_on_coordinate_binop C.field h_analytic_12 (hbja j)
  have h_loc_19726 : ∀ y : Space_1 N, y ≠ 0 → ∀ V, 0 ≤ measurable_fiber_integral_sum y V := fun y hy V => ((h_loc_12706 N 0).2 y hy).2 V |>.2.1
  have h_mem_1853 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (h_mem_137 z hz).1
  have h_loc_19828 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h_exists_93 : ∀ j, analytic_growth_bound h_le_4594 (fun z => z • w j z) ∧ ∃ Y, C.SmoothHomogeneousFamily ρ h_le_4594 X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.paired_bounds_of_parity_reduction → Y t z ∈ C.paired_bounds_of_parity_reduction := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (analytic_family_mono hL' (le_max_left _ _))
      (growth_bound_mono (analytic_growth_bound_apply h_le_1937 j) (le_max_right _ _))
  have h_loc_5647 : ∀ j, analytic_growth_bound h_le_4594 (fun z => z • w j z) := fun j => (h_exists_93 j).1
  have h_loc_2256 := fun j => (h_exists_93 j).2
  choose Y hY h_le_3682 using h_loc_2256
  have h_mem_425 : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    deriv_smul_at_zero_1 ((hwa j 0 h_loc_19828).differentiableAt)
  have h_loc_2708 : ∀ j, C.SmoothHomogeneousFamily ρ lie_congruence_specialization X₁ (fun z => z • w j z) (Y j) := fun j => smooth_homogeneous_family_mono (hY j) h_le_5255
  have hVx : ∀ j, analytic_growth_bound lie_congruence_specialization (fun z => z • w j z) := fun j => growth_bound_mono (h_loc_5647 j) h_le_5255
  have h_mem_971 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max automorphy_factor_submodule (N * automorphy_factor_submodule)) h_le_4594 * ‖X₁ z‖ := fun z hz =>
    (trace_denominator_estimate dimension_eq z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have h_exists_107 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_loc_6573 ∧
      variation_norm X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * lattice_weight_sum X₁ := by
    intro j
    refine h_mem_315 X₁ (fun z => z • w j z) (max A₀ 0)
      (growth_bound_mono dimension_eq.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (growth_bound_mono (h_loc_5647 j) (le_max_right _ _))
      h_mem_971 ?_
    intro z hz
    refine ⟨h_loc_20819 z hz, ?_⟩
    have coordinate_height_bound_one : ‖z‖ = 1 := by simpa using hz
    have bounded_integral_weighted_coeff := sphere_subset_closedBall hz
    rw [fiber_integral_smul, coordinate_height_bound_one, one_pow, one_mul]
    refine le_trans ?_ ((h_le_3715 z hz).2.1.trans h_le_1702)
    exact Finset.single_le_sum (f := fun j => measurable_fiber_integral_sum (X₁ z) (w j z)) (fun i _ => h_loc_19726 _ (h_mem_1853 z bounded_integral_weighted_coeff) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_exists_107
  have exists_square_parameter_configuration : ∀ j, measurable_fiber_integral_sum (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (variation_norm X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨h_mem_2316, h_loc_24499⟩ := hsC X₁ c L' _ (Y j) (analytic_family_mono hL' h_le_301) (hVx j) (h_loc_2708 j)
    obtain ⟨heI, h_mem_1801⟩ := h_le_329 X₁ B M' _ (Y j) (a j) (analytic_frame_mono dimension_eq h_le_5146) (hVx j) (h_loc_2708 j) (ha₁ j)
      ((ha₂ j).trans h_le_5913)
    have key := fiber_integral_perturbation_bound (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.local_exponent_sum_sub_correction δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_mem_2316 heI ?_ h_loc_24499 h_mem_1801
    · simp only [ConeMatrixWitness.local_exponent_sum_sub_correction] at key
      have det_eq_weight_two_minor : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (measurable_fiber_integral_sum (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (variation_norm X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_lt_718 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_loc_20638, h_le_2627, h_mem_1528, h_le_8416⟩ := analytic_family_on_closed_ball (h_loc_2708 j) h_lt_718
    obtain ⟨coordinate_height_bound_one, hz2, hz3⟩ := AnalyticPairBounds.analytic_bound_of_differential_exactness formHeight_1 h_loc_12706 h_loc_18719 h_loc_6447 C (δ := δ) hφ h_loc_20638
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) h_le_2627
      (fun z hz => h_le_3682 j t h_lt_718 z (ball_subset_closedBall hz) (h_mem_2536 z hz))
    have h_loc_957 := coordinate_height_bound_one x ⟨exp (h_loc_230 0) * c₀, by rw [h_mem_1528]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := h_le_3456 _ h_loc_957
    simp only [ConeMatrixWitness.local_exponent_sum_sub_correction] at hg
    have e2 : C.complex_curve_bound δ φ (fun z => exp (-t * a j z) • Y j t z) = C.complex_curve_bound δ φ (Y j t) := hz2
    have spe_100 : measurable_fiber_integral_sum ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        measurable_fiber_integral_sum (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, h_mem_1528, h_le_8416,
        h_mem_425 j]
    rw [e2, spe_100] at hg
    simpa [ConeMatrixWitness.local_exponent_sum_sub_correction] using hg
  have h_loc_9746 := AnalyticPairBounds.analytic_cone_matrix_estimate formHeight_1 C (δ := δ) hφ h_analytic_12 (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) h_mem_137 (fun z hz => (h_le_3715 z hz).1)
  have number_field_polynomial_4 := lattice_weight_sum_nonneg_1 X₁
  have h_loc_24591 : ∑ j, variation_norm X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + lattice_weight_sum X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + lattice_weight_sum X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right h_le_1702 (by linarith : (0:ℝ) ≤ 1 + lattice_weight_sum X₁), mul_nonneg hA₁ number_field_polynomial_4]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => exists_square_parameter_configuration j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (variation_norm X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, variation_norm X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have h_loc_2514 := mul_le_mul_of_nonneg_left h_loc_24591 hε.le
  have h_loc_108 : (2 * n + 1) * max A₀ 0 * (1 + lattice_weight_sum X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + lattice_weight_sum X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_loc_10743 := mul_le_mul_of_nonneg_left h_loc_108 hε.le
  have h_loc_13935 : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [h_arg_8028]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have analytic_polynomial_condition_of_special_linear : C.Dua_100 (X₁ 0) (b 0) := h_loc_14671 0 h_loc_19828
  have hfr : C.IntegralDifferentialBasis (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((h_loc_6447 N n C.toPair (X₁ 0) (h_mem_137 0 h_loc_19828)).2.1 (b 0) analytic_polynomial_condition_of_special_linear).2.1 (h_mem_2536 0 (by simp))
  have hg0 : 0 < sum_100 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → Space_1 N) :=
    ((h_loc_12706 N (n + 1)).1 _).2.1.2 hfr.2.2
  have h_loc_6259 : 0 < sum_100 (C.specialization_at_marked_point (X₁ 0) (b 0)) := ((h_loc_12706 C.P (n + 1)).1 _).2.1.2 analytic_polynomial_condition_of_special_linear.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 h_loc_19828).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (h_loc_230 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have h_loc_22665 : C.has_analytic_bound (X₁ 0) v := by
    rw [hα]; exact analytic_bound_smul hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have form_nonneg_of_mem : 0 < exists_bounded_radical_certificate (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_mem_1853 0 h_loc_19828)
    unfold exists_bounded_radical_certificate
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := h_loc_22665 (b 0)
  have h_le_4389 : Real.log (sum_100 (C.specialization_at_marked_point (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (exists_bounded_radical_certificate (X₁ 0)) +
        Real.log (sum_100 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → Space_1 N)) := by
    have := Real.log_le_log h_loc_6259 hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have h_mem_1466 := pairing_sum_le_neg_log h_loc_12706 (h_mem_1853 0 h_loc_19828) hg0
  have hei_109 := AnalyticPairBounds.analytic_linear_system_estimate formHeight_1 C hφ h_analytic_12 hba h_loc_14671 (fun z hz => ⟨h_loc_20819 z hz, (h_le_3715 z hz).2.2⟩)
  have hcmp := AnalyticPairBounds.analytic_vector_bound formHeight_1 h_loc_12706 h_arg_10657 C hδ hφ h_analytic_12 h_mem_137
  have h_loc_20884 : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.complex_curve_bound δ φ X₁ = C.complex_curve_bound δ φ X := h_arg_11741
  rw [h_loc_20884] at hei_109
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at h_le_4389
  have hfin : (n : ℝ) - ∑ j, measurable_fiber_integral_sum (X₁ 0) (w j 0) ≤ φ x + C.complex_curve_bound δ φ X + v := by
    linarith [h_mem_1466, hei_109, hcmp, h2, h_le_4389]
  linarith [hS, h_loc_9746, h_loc_2514, h_loc_10743, h_loc_13935, hfin]

end w_arith.Hyperbolic_1.Log_1
