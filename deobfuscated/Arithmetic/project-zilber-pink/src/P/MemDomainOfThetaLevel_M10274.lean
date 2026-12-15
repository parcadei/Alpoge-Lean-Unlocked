import Mathlib
import P.DifferentialIntegrality_M03930
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula

theorem scalar_extension_one {m : ℕ} : bifiltration_and_deriv_compatibility_of_over (1 : transform_compatible m ℚ) = 1 := by
  unfold bifiltration_and_deriv_compatibility_of_over; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_theta_level_one_iff {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) ↔ y ∈ D.X := by
  simp [ThetaLevelHypotheses, scalar_extension_one]

theorem mem_domain_of_theta_level {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : y ∈ D.X := by
  simp only [ThetaLevelHypotheses, Set.mem_setOf_eq] at h; exact h.1

theorem inner_product_bound_nonneg_2 (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : 0 ≤ sum_100 D y := by
  unfold analytic_on_complex_ball.sum_100; exact norm_nonneg _

theorem integral_test_nonneg (D : IsHypersurfacePresentation) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : 0 ≤ isi_100 D k f y := by
  unfold isi_100; positivity

theorem local_seminorm_zero (D : IsHypersurfacePresentation) (k : ℕ) (y : complex_coordinate_condition D.n ℝ) : isi_100 D k 0 y = 0 := by
  unfold isi_100; simp

theorem local_seminorm_sub_le (D : IsHypersurfacePresentation) (k : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (f - g) y ≤ isi_100 D k f y + isi_100 D k g y := by
  unfold isi_100; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem local_seminorm_add_le (D : IsHypersurfacePresentation) (k : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (f + g) y ≤ isi_100 D k f y + isi_100 D k g y := by
  unfold isi_100; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem weighted_norm_smul (D : IsHypersurfacePresentation) (k : ℕ) (c : ℂ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (c • f) y = ‖c‖ * isi_100 D k f y := by
  unfold isi_100; rw [Pi.smul_apply, norm_smul]; ring

theorem weighted_norm_mul (D : IsHypersurfacePresentation) (a b : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D (a + b) (f * g) y = isi_100 D a f y * isi_100 D b g y := by
  unfold isi_100
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (inner_product_bound_nonneg_2 D y) a)]; ring

theorem differentiable_germ_add_2 {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f + g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem differentiable_germ_sub_1 {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f - g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem differentiable_germ_mul {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f * g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem differentiable_germ_smul_1 {D : IsHypersurfacePresentation} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (c : ℂ) : D.DifferentiablePointGerm (c • f) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem differentiable_germ_zero {D : IsHypersurfacePresentation} : D.DifferentiablePointGerm (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem polynomial_growth_add_1 {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f g : complex_coordinate_condition m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have h_loc_13298 : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have evr_100 : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have blm_100 : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') h_loc_13298) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem polynomial_growth_neg_1 {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {g : complex_coordinate_condition m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem polynomial_growth_mul_1 {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f g : complex_coordinate_condition m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem polynomial_growth_const_mul_1 {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f : complex_coordinate_condition m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem analytic_bounds_add_1 {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f + g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_germ_add_2 hf.1 hg.1, polynomial_growth_add_1 hf.2 hg.2⟩

theorem analytic_matrix_bounds_sub_1 {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f - g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  refine ⟨differentiable_germ_sub_1 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := polynomial_growth_add_1 hf.2 (polynomial_growth_neg_1 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem analytic_matrix_bounds_mul {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f * g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_germ_mul hf.1 hg.1, polynomial_growth_mul_1 hf.2 hg.2⟩

theorem analytic_matrix_bounds_smul {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (c : ℂ) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (c • f) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_germ_smul_1 hf.1 c, polynomial_growth_const_mul_1 c hf.2⟩

theorem analytic_bounds_zero {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close
  exact ⟨differentiable_germ_zero, 0, 0, fun y _ => by simp⟩

theorem analytic_bounds_of_rational_matrix {D : IsHypersurfacePresentation} {u : complex_coordinate_condition D.n ℝ → ℂ} (hu : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D 1 u) (l : transform_compatible D.n ℚ) : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l u := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (mem_theta_level_one_iff.mpr (mem_domain_of_theta_level hy))⟩

theorem automorphy_factor_power_identity {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ} (wed_100 : FilteredRationalSection D Γ 1 K v)
    {γ : matrix_transformation_group D.n} (hγ : γ ∈ Γ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ K * v y := by
  unfold FilteredRationalSection at wed_100
  exact wed_100.2 γ hγ (by rw [mul_one, one_mul]) y (mem_theta_level_one_iff.mpr hy)

theorem analytic_matrix_bounds_of_section {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ} (wed_100 : FilteredRationalSection D Γ 1 K v) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D 1 v := by
  unfold FilteredRationalSection at wed_100; exact wed_100.1

theorem filtered_section_add {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v w : complex_coordinate_condition D.n ℝ → ℂ}
    (wed_100 : FilteredRationalSection D Γ 1 K v) (hw : FilteredRationalSection D Γ 1 K w) : FilteredRationalSection D Γ 1 K (v + w) := by
  unfold FilteredRationalSection
  refine ⟨analytic_bounds_add_1 (analytic_matrix_bounds_of_section wed_100) (analytic_matrix_bounds_of_section hw), fun γ hγ _ y hy => ?_⟩
  have hy' := mem_theta_level_one_iff.mp hy
  simp only [Pi.add_apply]
  rw [automorphy_factor_power_identity wed_100 hγ hy', automorphy_factor_power_identity hw hγ hy']; ring

theorem filtered_section_smul_2 {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ}
    (wed_100 : FilteredRationalSection D Γ 1 K v) (c : ℂ) : FilteredRationalSection D Γ 1 K (c • v) := by
  unfold FilteredRationalSection
  refine ⟨analytic_matrix_bounds_smul (analytic_matrix_bounds_of_section wed_100) c, fun γ hγ _ y hy => ?_⟩
  have hy' := mem_theta_level_one_iff.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [automorphy_factor_power_identity wed_100 hγ hy']; ring

theorem filtered_section_zero_1 {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} : FilteredRationalSection D Γ 1 K (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold FilteredRationalSection
  exact ⟨analytic_bounds_zero, fun γ _ _ y _ => by simp⟩

theorem wronskian_valuation_bounds_mono_1 {D : IsHypersurfacePresentation} {Z Z' : ℕ} {y : complex_coordinate_condition D.n ℝ} (h : Z ≤ Z') (hT : WronskianValuationBounds D Z y) : WronskianValuationBounds D Z' y := by
  unfold WronskianValuationBounds at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have int_109 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem paired_transform_approximation_mono_1 {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → transform_compatible D.n ℚ} {x : complex_coordinate_condition D.n ℝ} (h : paired_transform_approximation D y₀ t η T l x) (hT : T ≤ T') : paired_transform_approximation D y₀ t η T' l x := by
  unfold paired_transform_approximation GermExpressionBound at *
  obtain ⟨⟨h_loc_3150, module_condition_of_valuation_and_aut, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨wronskian_valuation_bounds_mono_1 hT h_loc_3150, module_condition_of_valuation_and_aut, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem lattice_embedding_antitone {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T T' k : ℕ} {f : IsQuasiperiodicLift D} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T k f) (h : T' ≤ T) : ProjectiveLatticeEmbedding D y₀ t η Γ B T' k f := by
  unfold ProjectiveLatticeEmbedding at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (paired_transform_approximation_mono_1 hx h)⟩

theorem lattice_embedding_section_estimate {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T k k₀ : ℕ} {f : IsQuasiperiodicLift D} {u : complex_coordinate_condition D.n ℝ → ℂ} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T k f) (hu : FilteredRationalSection D Γ 1 k₀ u) :
    ProjectiveLatticeEmbedding D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold ProjectiveLatticeEmbedding box_parametrization_principle at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨analytic_matrix_bounds_mul (analytic_bounds_of_rational_matrix (analytic_matrix_bounds_of_section hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := automorphy_factor_power_identity hu hγ (mem_domain_of_theta_level hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem lattice_embedding_scalar_estimate {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T K : ℕ} {F : IsQuasiperiodicLift D} {v : complex_coordinate_condition D.n ℝ → ℂ} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T K F) (wed_100 : FilteredRationalSection D Γ 1 K v) (c : ℂ) :
    ProjectiveLatticeEmbedding D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold ProjectiveLatticeEmbedding box_parametrization_principle at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨analytic_matrix_bounds_smul (analytic_matrix_bounds_sub_1 (h1 i l hl y hy).1 (analytic_bounds_of_rational_matrix (analytic_matrix_bounds_of_section wed_100) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := automorphy_factor_power_identity wed_100 hγ (mem_domain_of_theta_level hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem filtered_section_subgroup {D : IsHypersurfacePresentation} {Γ Γ' : Subgroup (matrix_transformation_group D.n)} {l : transform_compatible D.n ℚ} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ}
    (wed_100 : FilteredRationalSection D Γ' l K v) (h : Γ ≤ Γ') : FilteredRationalSection D Γ l K v := by
  unfold FilteredRationalSection at *
  exact ⟨wed_100.1, fun γ hγ => wed_100.2 γ (h hγ)⟩

theorem analytic_matrix_bounds_sum {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → complex_coordinate_condition D.n ℝ → ℂ)
    (h : ∀ j ∈ s, polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (F j)) : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analytic_bounds_zero (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact analytic_bounds_add_1 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conjugate_eq_of_commute {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} {l : transform_compatible D.n ℚ} (h : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) : pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ = l := by
  have h1 : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 := by
    unfold pairing_condition_of_abs_det_le
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem lattice_embedding_linear_combination {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T k m : ℕ} {f : Fin m → IsQuasiperiodicLift D} (hf : ∀ j, ProjectiveLatticeEmbedding D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    ProjectiveLatticeEmbedding D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold ProjectiveLatticeEmbedding box_parametrization_principle at *
  refine ⟨fun i l hl y hy => ⟨analytic_matrix_bounds_sum _ _ fun j _ => analytic_matrix_bounds_smul ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem weighted_norm_sum_le {D : IsHypersurfacePresentation} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ)
    (h : ∀ j, isi_100 D k (F j) y ≤ 1) : isi_100 D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold isi_100 at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(sum_100 D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(sum_100 D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(sum_100 D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem exponential_parameter_bound (s B κ d₀ K Y isa_101 extension_set_of_finset e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (isa_101 + (extension_set_of_finset + e₁) * isa_101) + 2 * (5 ^ isa_101 * 3 ^ ((extension_set_of_finset + e₁) * isa_101) * ((extension_set_of_finset + e₁) * isa_101 + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ extension_set_of_finset + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ isa_101 ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (extension_set_of_finset + e₁) * isa_101 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have aev_102 : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans aev_102 hB
  have h_lt_54 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h_loc_22355 : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have h_loc_6165 : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have h_lt_325 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have h_loc_7534 : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have h_loc_3706 : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have h_le_6189 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have h_loc_5254 : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ extension_set_of_finset ≤ A ^ extension_set_of_finset :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) extension_set_of_finset
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (extension_set_of_finset + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ extension_set_of_finset ≤ A ^ (extension_set_of_finset + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have spe_100 : (s : ℝ) ^ e₁ ≤ A ^ (extension_set_of_finset + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have finite_prime_condition_of_max_valuation_diff : (1 : ℝ) ≤ A ^ (extension_set_of_finset + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (extension_set_of_finset + e₁) := by linarith
  have ten_101 : ((s : ℝ) + κ) ^ isa_101 ≤ 5 ^ isa_101 * A ^ m := by
    calc ((s : ℝ) + κ) ^ isa_101 ≤ (5 * A ^ (extension_set_of_finset + e₁)) ^ isa_101 := pow_le_pow_left₀ (by positivity) hsum isa_101
      _ = 5 ^ isa_101 * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have h_loc_15853 : ((s : ℝ) + κ) ^ isa_101 ≤ B := by
    refine le_trans ten_101 ?_
    have h_le_7763 : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with h_le_610 | h_le_610
    · have complex_derivative_eq : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ isa_101 * A ^ m ≤ ((s : ℝ) ^ 3) ^ isa_101 * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 isa_101) (pow_le_pow_left₀ (by linarith) complex_derivative_eq m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (isa_101 + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := h_loc_22355
    · have coefficient_norm_4 : 1 ≤ L := by linarith
      have complex_derivative_eq : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) h_loc_22355
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) h_lt_54
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ isa_101 * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ isa_101 * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.pow_div_factorial_le_exp L h_lt_325 (m + 1)
      rw [h_loc_6165] at parabolic_lie_automorphism_exp_of_nilpotent_ad
      calc (5 : ℝ) ^ isa_101 * A ^ m ≤ 5 ^ isa_101 * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) complex_derivative_eq m) (by positivity)
        _ = (5 ^ isa_101 * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := parabolic_lie_automorphism_exp_of_nilpotent_ad
  exact_mod_cast h_loc_15853

open scoped BoundedContinuousFunction

def bounded_transform_pair_data (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ // AffineLieMorphism D B (t p.1) p.2.1 ∧ p.2.2 ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over p.2.1)}

instance bounded_pair_topology (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (B : ℕ) : TopologicalSpace (bounded_transform_pair_data D t B) := ⊥

instance bounded_pair_discrete (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (B : ℕ) : DiscreteTopology (bounded_transform_pair_data D t B) := ⟨rfl⟩

def complex_coordinate_value {D : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {B : ℕ} (K : ℕ) (F : IsQuasiperiodicLift D) (p : bounded_transform_pair_data D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(sum_100 D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem norm_coordinate_eq_integral_test {D : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {B : ℕ} (K : ℕ) (F : IsQuasiperiodicLift D) (p : bounded_transform_pair_data D t B) :
    ‖complex_coordinate_value K F p‖ = isi_100 D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold complex_coordinate_value isi_100; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def bounded_coordinate_function {D : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {B : ℕ} (K : ℕ) (F : IsQuasiperiodicLift D) (C : ℝ)
    (h : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value K F p‖ ≤ C) : bounded_transform_pair_data D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (complex_coordinate_value K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (complex_coordinate_value K F x) (complex_coordinate_value K F y); linarith [h x, h y]

theorem coordinate_value_eq {D : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {B : ℕ} (K : ℕ) (F : IsQuasiperiodicLift D) (C : ℝ)
    (h : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value K F p‖ ≤ C) (p : bounded_transform_pair_data D t B) : bounded_coordinate_function K F C h p = complex_coordinate_value K F p := rfl

def complex_linear_combination {D : IsHypersurfacePresentation} {m : ℕ} (f : Fin m → IsQuasiperiodicLift D) (a : Fin m → ℂ) : IsQuasiperiodicLift D := fun i l => ∑ j, a j • f j i l

def theta_level_transform_data {D : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {B : ℕ} (i : Fin 2) (l : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ)
    (hl : AffineLieMorphism D B (t i) l) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : bounded_transform_pair_data D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem finite_estimate_of_integral_bounds : analytic_on_complex_ball.smooth_continuity_condition_2 → polynomial_differentiation_condition_1.continuous_differential_condition_4 → differential_integrality_bound → integral_derivative_condition_1 → differentiable_function_integral_estimate → differential_integrality_condition_1 := by
  intro h_loc_18719 h_loc_4534 h_arg_11518 h_le_2504 h_arg_14266 η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨isa_101, tau_pow_mem, -, hA⟩ := h_arg_11518 η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨extension_set_of_finset, h_loc_14616, -, hL⟩ := h_le_2504 D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨scaled_observable_family, hM⟩ := h_loc_4534 D₀ h_loc_11894.exists_limit_polynomial_system.1 n
  obtain ⟨c, h_loc_24499, extension_size_le, hc⟩ : ∃ c : ℕ, isa_101 ≤ c ∧ extension_set_of_finset ≤ c ∧ 3 * (isa_101 + (extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) +
      2 * (5 ^ isa_101 * 3 ^ ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) * ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101 + 1).factorial) + 1 ≤ c :=
    ⟨3 * (isa_101 + (extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) + 2 * (5 ^ isa_101 * 3 ^ ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) *
      ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101 + 1).factorial) + 1 + isa_101 + extension_set_of_finset, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ N z f hk hk₀ hB h_arg_14177 hf
  have hΓ : Γ ≤ D.norm_kronecker_eq_mul 3 := h_arg_1258.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_loc_18719 D
  have h_loc_3952 : ∀ y ∈ D.X, 0 < sum_100 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have det_eq_weight_two_minor : 2 ≤ X + Y + 2 := by omega
  have h_lt_1297 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_loc_8274 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left det_eq_weight_two_minor c
  have h_le_4167 : isa_101 ≤ k₀ := by omega
  have h_le_3510 : (X + 2) ^ extension_set_of_finset ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) extension_set_of_finset) (Nat.pow_le_pow_right (by omega) extension_size_le)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_arg_13883, h_arg_6352, h_arg_2006⟩ := hL D ι X t h_arg_6818 hn hBC h_loc_4299 B k₀ h_le_3510
  have h_loc_17717 : FilteredRationalSection D Γ 1 k₀ u₀ := filtered_section_subgroup h_arg_13883.1 hΓ
  have hde : differential_anticommutes_with_action D ≤ n := by
    unfold differential_anticommutes_with_action mollify_support_and_fderiv
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ scaled_observable_family * Y * (k₀ + k + 1) ^ differential_anticommutes_with_action D := ⟨_, rfl⟩
  have h_le_7251 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (scaled_observable_family + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ scaled_observable_family ≤ (X + Y + k + k₀ + 2) ^ scaled_observable_family := Nat.pow_le_pow_left (by omega) scaled_observable_family
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ differential_anticommutes_with_action D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ scaled_observable_family * Y * (k₀ + k + 1) ^ differential_anticommutes_with_action D ≤ (X + Y + k + k₀ + 2) ^ scaled_observable_family * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (scaled_observable_family + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ extension_set_of_finset := ⟨_, rfl⟩
  have h_loc_7847 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_le_6383 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have h_le_1469 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_loc_17468 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ extension_set_of_finset + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_le_6383)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ isa_101 ≤ B := by
    have := exponential_parameter_bound (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y isa_101 extension_set_of_finset (scaled_observable_family + n + 1) c (by omega) (by omega) (by omega)
      h_le_7251 (by omega) hc hB h_loc_17468
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_arg_6818 hn hBC h_arg_1258 h1 h2
  have h_mem_1604 : ∀ a, ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ c) k (complex_linear_combination f a) := fun a => lattice_embedding_linear_combination (fun j => (hf j).1) a
  have h_loc_9968 : ∀ a, ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ isa_101) k (complex_linear_combination f a) :=
    fun a => lattice_embedding_antitone (h_mem_1604 a) (Nat.pow_le_pow_right hB1 h_loc_24499)
  have h_loc_16413 : ∀ j i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold differential_bound box_parametrization_principle at this; exact this
  have h_le_7829 : ∀ a i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (complex_linear_combination f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => weighted_norm_sum_le a (fun j => f j i l) y (fun j => h_loc_16413 j i l hl y hy)
  have h_mem_1790 : ∀ a i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → FilteredRationalSection D Γ l k (complex_linear_combination f a i l) := by
    intro a i l y hl hy
    have h := h_mem_1604 a
    unfold ProjectiveLatticeEmbedding box_parametrization_principle at h
    unfold FilteredRationalSection
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conjugate_eq_of_commute hcomm] at e
  have hei_109 : ∀ a i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → ∀ M : ℝ,
      (∀ y' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * complex_linear_combination f a i l) y' ≤ M) →
        isi_100 D k (complex_linear_combination f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have eva_108 : (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_le_7829 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_arg_2006 Γ Y k (complex_linear_combination f a i l) _ i l h_arg_1258 hl (h_mem_1790 a i l y hl hy)).2 hk
      (isLUB_csSup eva_108 hbdd)
    calc isi_100 D k (complex_linear_combination f a i l) y ≤ sSup (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : bounded_transform_pair_data D t B), ‖complex_coordinate_value (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_coordinate_eq_integral_test]
    show isi_100 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [weighted_norm_mul]
    have a1 := h_arg_6352 _ (mem_domain_of_theta_level p.2.2)
    have a2 := h_loc_16413 j _ _ p.2.1 _ p.2.2
    have a3 := integral_test_nonneg D k (f j p.1.1 p.1.2.1) p.1.2.2
    have le_one_sub_inv_mul := integral_test_nonneg D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (bounded_transform_pair_data D t B →ᵇ ℂ),
      g = fun j => bounded_coordinate_function (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_loc_1094 : ∀ (a : Fin (N + 1) → ℂ) (p : bounded_transform_pair_data D t B),
      (∑ j, a j • g j) p = complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, coordinate_value_eq, complex_coordinate_value, complex_linear_combination, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (bounded_transform_pair_data D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', filtered_section_add hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold complex_coordinate_value; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, filtered_section_zero_1, fun p => by simp [complex_coordinate_value]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, filtered_section_smul_2 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold complex_coordinate_value; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_mem_705 : ∀ φ, φ ∈ V ↔ ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_loc_22982 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : bounded_transform_pair_data D t B →ᵇ ℂ) p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p := fun φ => (h_mem_705 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : bounded_transform_pair_data D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(sum_100 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold complex_coordinate_value; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_domain_of_theta_level p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_arg_14177.2 _ (hW φ).1
    choose b hb using hb
    have h_linIndep_5 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_linIndep_5.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (bounded_transform_pair_data D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_loc_466 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_measurable_43 : ∀ i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → isi_100 D k (complex_linear_combination f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hei_109 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (theta_level_transform_data i l y' hl hy')
      rw [h_loc_1094, norm_coordinate_eq_integral_test] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_le_888 : ∀ i l, complex_linear_combination f a i l = (m : ℂ) • complex_linear_combination f a' i l := by
      intro i l; funext y
      have h_loc_5390 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [complex_linear_combination, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_lt_825 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_loc_11600 : differential_bound D t B k (complex_linear_combination f a') 1 := by
      unfold differential_bound box_parametrization_principle; intro i l hl y hy
      have h1 := h_measurable_43 i l y hl hy
      rw [h_le_888, weighted_norm_smul, h_lt_825] at h1
      nlinarith [integral_test_nonneg D k (complex_linear_combination f a' i l) y]
    obtain ⟨v', hv', h_arg_13070⟩ := hA D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ κ (complex_linear_combination f a') u₀ h_le_4167 hBA (h_loc_9968 a')
      h_loc_11600 h_loc_17717 h_arg_6352
    unfold differential_bound box_parametrization_principle at h_arg_13070
    have h_loc_8836 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p -
        complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_le_888 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p - complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a' i l - v') p := by
        unfold complex_coordinate_value
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(sum_100 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_lt_825, norm_coordinate_eq_integral_test]
      exact mul_le_mul_of_nonneg_left (h_arg_13070 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_loc_1094] at h2
      have h3 := norm_sub_norm_le (complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p)
        (complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_mem_705 _).mpr ⟨(m : ℂ) • v', filtered_section_smul_2 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, coordinate_value_eq, h_loc_1094]
      exact hdiff p
    have h_loc_1758 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have has_deriv_at_linear_mul_difference : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_le_6272 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log has_deriv_at_linear_mul_difference, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_loc_1758 hnorm (norm_nonneg _) has_deriv_at_linear_mul_difference.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_le_6272 has_deriv_at_linear_mul_difference.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ has_deriv_at_linear_mul_difference.ne', one_mul]
  have h_loc_3192 := h_arg_14266 (bounded_transform_pair_data D t B →ᵇ ℂ) U V (min N d₀) h_loc_22982 h_loc_466
  have h_linIndep_45 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_linIndep_29 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_linIndep_29.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_loc_3192
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold box_parametrization_principle
  intro i l hl y hy
  have house_zero_2 : ∀ y' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * complex_linear_combination f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (theta_level_transform_data i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_loc_1094] at h1
    have h2 := norm_coordinate_eq_integral_test (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) (theta_level_transform_data i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hei_109 a i l y hl hy 0 house_zero_2
  rw [mul_zero] at h1
  have h2 : isi_100 D k (complex_linear_combination f a i l) y = 0 := le_antisymm h1 (integral_test_nonneg _ _ _ _)
  unfold isi_100 at h2
  have hsq : 0 < √(sum_100 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_loc_3952 y (mem_domain_of_theta_level hy)) k)
  have h3 : ‖complex_linear_combination f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [complex_linear_combination, Finset.sum_apply] using h3

end finite_scale_index.is_adjoint_weight_basis
