import Mathlib
import P.CompatibleLevelOperators_M07053
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation ThresholdIndexedPath)

theorem over_preserves_structure_one {m : ℕ} : bifiltration_and_deriv_compatibility_of_over (1 : transform_compatible m ℚ) = 1 := by
  unfold bifiltration_and_deriv_compatibility_of_over; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_theta_level_one_iff_1 {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) ↔ y ∈ D.X := by
  simp [ThetaLevelHypotheses, over_preserves_structure_one]

theorem mem_domain_of_mem_theta_level {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : y ∈ D.X := by
  simp only [ThetaLevelHypotheses, Set.mem_setOf_eq] at h; exact h.1

theorem inner_product_bound_nonneg_3 (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : 0 ≤ sum_100 D y := by
  unfold analytic_on_complex_ball.sum_100; exact norm_nonneg _

theorem local_size_nonneg (D : IsHypersurfacePresentation) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : 0 ≤ isi_100 D k f y := by
  unfold isi_100; positivity

theorem local_size_zero (D : IsHypersurfacePresentation) (k : ℕ) (y : complex_coordinate_condition D.n ℝ) : isi_100 D k 0 y = 0 := by
  unfold isi_100; simp

theorem local_size_sub_le_add (D : IsHypersurfacePresentation) (k : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (f - g) y ≤ isi_100 D k f y + isi_100 D k g y := by
  unfold isi_100; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem section_value_add (D : IsHypersurfacePresentation) (k : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (f + g) y ≤ isi_100 D k f y + isi_100 D k g y := by
  unfold isi_100; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem local_norm_smul (D : IsHypersurfacePresentation) (k : ℕ) (c : ℂ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D k (c • f) y = ‖c‖ * isi_100 D k f y := by
  unfold isi_100; rw [Pi.smul_apply, norm_smul]; ring

theorem weighted_value_mul (D : IsHypersurfacePresentation) (a b : ℕ) (f g : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    isi_100 D (a + b) (f * g) y = isi_100 D a f y * isi_100 D b g y := by
  unfold isi_100
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (inner_product_bound_nonneg_3 D y) a)]; ring

theorem differentiable_point_germ_add_1 {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f + g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem differentiable_point_germ_sub_1 {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f - g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem differentiable_point_germ_mul {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f * g) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem differentiable_point_germ_smul_1 {D : IsHypersurfacePresentation} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (c : ℂ) : D.DifferentiablePointGerm (c • f) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem differentiable_point_germ_zero {D : IsHypersurfacePresentation} : D.DifferentiablePointGerm (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold IsHypersurfacePresentation.DifferentiablePointGerm
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem polynomial_growth_add {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f g : complex_coordinate_condition m ℝ → ℂ}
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

theorem polynomial_growth_neg {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {g : complex_coordinate_condition m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem polynomial_growth_mul {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f g : complex_coordinate_condition m ℝ → ℂ}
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

theorem polynomial_growth_const_mul {m : ℕ} {S : Set (complex_coordinate_condition m ℝ)} {f : complex_coordinate_condition m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem analytic_matrix_bounds_add {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f + g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_point_germ_add_1 hf.1 hg.1, polynomial_growth_add hf.2 hg.2⟩

theorem analytic_matrix_bounds_sub {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f - g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  refine ⟨differentiable_point_germ_sub_1 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := polynomial_growth_add hf.2 (polynomial_growth_neg hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem analytic_matrix_bounds_mul_1 {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (hg : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l g) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (f * g) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_point_germ_mul hf.1 hg.1, polynomial_growth_mul hf.2 hg.2⟩

theorem analytic_matrix_bounds_smul_2 {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l f) (c : ℂ) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (c • f) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  exact ⟨differentiable_point_germ_smul_1 hf.1 c, polynomial_growth_const_mul c hf.2⟩

theorem analytic_matrix_bounds_zero {D : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close
  exact ⟨differentiable_point_germ_zero, 0, 0, fun y _ => by simp⟩

theorem analytic_matrix_bounds_of_polynomial {D : IsHypersurfacePresentation} {u : complex_coordinate_condition D.n ℝ → ℂ} (hu : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D 1 u) (l : transform_compatible D.n ℚ) : polynomial_differentiation_condition_1.dist_le_of_observable_family_close D l u := by
  unfold polynomial_differentiation_condition_1.dist_le_of_observable_family_close at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (mem_theta_level_one_iff_1.mpr (mem_domain_of_mem_theta_level hy))⟩

theorem arithmetic_action_automorphy {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ} (wed_100 : FilteredRationalSection D Γ 1 K v)
    {γ : matrix_transformation_group D.n} (hγ : γ ∈ Γ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ K * v y := by
  unfold FilteredRationalSection at wed_100
  exact wed_100.2 γ hγ (by rw [mul_one, one_mul]) y (mem_theta_level_one_iff_1.mpr hy)

theorem analytic_bounds_of_rational_section {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ} (wed_100 : FilteredRationalSection D Γ 1 K v) :
    polynomial_differentiation_condition_1.dist_le_of_observable_family_close D 1 v := by
  unfold FilteredRationalSection at wed_100; exact wed_100.1

theorem filtered_section_add_1 {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v w : complex_coordinate_condition D.n ℝ → ℂ}
    (wed_100 : FilteredRationalSection D Γ 1 K v) (hw : FilteredRationalSection D Γ 1 K w) : FilteredRationalSection D Γ 1 K (v + w) := by
  unfold FilteredRationalSection
  refine ⟨analytic_matrix_bounds_add (analytic_bounds_of_rational_section wed_100) (analytic_bounds_of_rational_section hw), fun γ hγ _ y hy => ?_⟩
  have hy' := mem_theta_level_one_iff_1.mp hy
  simp only [Pi.add_apply]
  rw [arithmetic_action_automorphy wed_100 hγ hy', arithmetic_action_automorphy hw hγ hy']; ring

theorem filtered_section_smul {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} {v : complex_coordinate_condition D.n ℝ → ℂ}
    (wed_100 : FilteredRationalSection D Γ 1 K v) (c : ℂ) : FilteredRationalSection D Γ 1 K (c • v) := by
  unfold FilteredRationalSection
  refine ⟨analytic_matrix_bounds_smul_2 (analytic_bounds_of_rational_section wed_100) c, fun γ hγ _ y hy => ?_⟩
  have hy' := mem_theta_level_one_iff_1.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [arithmetic_action_automorphy wed_100 hγ hy']; ring

theorem filtered_section_zero {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {K : ℕ} : FilteredRationalSection D Γ 1 K (0 : complex_coordinate_condition D.n ℝ → ℂ) := by
  unfold FilteredRationalSection
  exact ⟨analytic_matrix_bounds_zero, fun γ _ _ y _ => by simp⟩

theorem wronskian_bounds_transfer {D : IsHypersurfacePresentation} {Z Z' : ℕ} {y : complex_coordinate_condition D.n ℝ} (h : Z ≤ Z') (hT : WronskianValuationBounds D Z y) : WronskianValuationBounds D Z' y := by
  unfold WronskianValuationBounds at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have int_109 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem paired_transform_approximation_mono {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → transform_compatible D.n ℚ} {x : complex_coordinate_condition D.n ℝ} (h : paired_transform_approximation D y₀ t η T l x) (hT : T ≤ T') : paired_transform_approximation D y₀ t η T' l x := by
  unfold paired_transform_approximation GermExpressionBound at *
  obtain ⟨⟨h_loc_3150, module_condition_of_valuation_and_aut, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨wronskian_bounds_transfer hT h_loc_3150, module_condition_of_valuation_and_aut, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem lattice_embedding_mono {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T T' k : ℕ} {f : IsQuasiperiodicLift D} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T k f) (h : T' ≤ T) : ProjectiveLatticeEmbedding D y₀ t η Γ B T' k f := by
  unfold ProjectiveLatticeEmbedding at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (paired_transform_approximation_mono hx h)⟩

theorem embedding_mul_filtered_section {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T k k₀ : ℕ} {f : IsQuasiperiodicLift D} {u : complex_coordinate_condition D.n ℝ → ℂ} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T k f) (hu : FilteredRationalSection D Γ 1 k₀ u) :
    ProjectiveLatticeEmbedding D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold ProjectiveLatticeEmbedding box_parametrization_principle at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨analytic_matrix_bounds_mul_1 (analytic_matrix_bounds_of_polynomial (analytic_bounds_of_rational_section hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := arithmetic_action_automorphy hu hγ (mem_domain_of_mem_theta_level hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem embedding_of_filtered_section {D : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {η : ℝ} {Γ : Subgroup (matrix_transformation_group D.n)}
    {B T K : ℕ} {F : IsQuasiperiodicLift D} {v : complex_coordinate_condition D.n ℝ → ℂ} (hT : ProjectiveLatticeEmbedding D y₀ t η Γ B T K F) (wed_100 : FilteredRationalSection D Γ 1 K v) (c : ℂ) :
    ProjectiveLatticeEmbedding D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold ProjectiveLatticeEmbedding box_parametrization_principle at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨analytic_matrix_bounds_smul_2 (analytic_matrix_bounds_sub (h1 i l hl y hy).1 (analytic_matrix_bounds_of_polynomial (analytic_bounds_of_rational_section wed_100) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := arithmetic_action_automorphy wed_100 hγ (mem_domain_of_mem_theta_level hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem ordered_family_iso_refl (D : IsHypersurfacePresentation) : D.OrderedFamilyIso D 1 := by
  unfold IsHypersurfacePresentation.OrderedFamilyIso IsHypersurfacePresentation.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : transform_compatible D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem rational_matrix_bound_one {D : IsHypersurfacePresentation} : rational_matrix_bound_2 1 (1 : transform_compatible D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_neg_le_half_pow (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem half_pow_twice_le_exp_neg (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_error_sum_le_half_pow (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := exp_neg_le_half_pow (2 * κ)
  have hb := mul_exp_neg_le_one ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have analytic_polynomial_condition_of_special_linear := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 analytic_polynomial_condition_of_special_linear hb hm ⊢
  nlinarith

theorem pow_le_weighted_degree_bound (W k k₀ κ cS continuous_dbar_norm_sq_sum : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have det_eq_weight_two_minor : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ det_eq_weight_two_minor
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left det_eq_weight_two_minor _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have int_109 : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum ≤ s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ continuous_dbar_norm_sq_sum := Nat.pow_le_pow_left hb' continuous_dbar_norm_sq_sum
      _ = s ^ ((2 * cS + 9) * continuous_dbar_norm_sq_sum) := (pow_mul s _ continuous_dbar_norm_sq_sum).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ continuous_dbar_norm_sq_sum))
  have lie_weight_generator : s ≤ s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum + 2 ≤
      s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1)) * s := Nat.mul_le_mul_left _ det_eq_weight_two_minor
    rw [pow_succ]; omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1) + 1) * cS ≤ (2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1) + 1 ≤ (2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (continuous_dbar_norm_sq_sum + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem complex_matrix_integral_differential : integral_differential_condition_5 := by
  intro hS hD η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨continuous_dbar_norm_sq_sum, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ κ f u₀ hk₀ hB hT h_loc_16413 h_mem_1062 h_arg_6352
  have dif_105 : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (X : ℤ) := by unfold bounded_presentation_embedding at hBC; exact hBC.2.2.2.2.1
  have h_loc_1476 := hD' D X hn h_arg_6818 dif_105
  have hSc := hS' D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258
  have h_loc_24499 : cS + 1 ≤ (2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have matrix_comparison_of_local_data : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_le_8713 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_mem_1416 : ∀ (K κ' : ℕ) (C : ℝ) (w : complex_coordinate_condition D.n ℝ → ℂ), 0 < K → 1 ≤ C → FilteredRationalSection D Γ 1 K w →
      (∀ y ∈ D.X, isi_100 D K w y ≤ C) → ∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + K + κ' + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_loc_3150
    have analytic_geometry : 0 < C := by linarith
    have twice_const_le : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg analytic_geometry.le]
    have hb : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1), isi_100 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [local_norm_smul, twice_const_le]
      exact (inv_mul_le_iff₀ analytic_geometry).mpr (by linarith [hwb y (mem_theta_level_one_iff_1.mp hy)])
    have := h_loc_1476 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_arg_1258 (ordered_family_iso_refl D) (mul_one _) rational_matrix_bound_one hK0
      (filtered_section_smul hw _) hb y (mem_theta_level_one_iff_1.mpr hy) h_loc_3150
    rw [local_norm_smul, twice_const_le] at this
    exact (inv_mul_le_iff₀ analytic_geometry).mp this
  have h_loc_22562 : ∀ y, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
      ¬ WronskianValuationBounds D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y := by
    intro y h h'
    exact h (wronskian_bounds_transfer (Nat.pow_le_pow_left (by omega) _) h')
  have h_loc_11600 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (f i l) y ≤ 1 := by
    unfold differential_bound box_parametrization_principle at h_loc_16413; exact h_loc_16413
  have h_mem_2490 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [weighted_value_mul]
    have a := h_arg_6352 y (mem_domain_of_mem_theta_level hy)
    have b := h_loc_11600 i l hl y hy
    have c0 := local_size_nonneg D k₀ u₀ y
    have c1 := local_size_nonneg D k (f i l) y
    nlinarith
  have h_le_396 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_loc_3150
    rw [weighted_value_mul]
    have a := h_mem_1416 k₀ (2 * κ + 2 * cS + 3) 1 u₀ matrix_comparison_of_local_data le_rfl h_mem_1062 h_arg_6352 y (mem_domain_of_mem_theta_level hy) (h_loc_22562 y h_loc_3150)
    have b := h_loc_11600 i l hl y hy
    have c1 := local_size_nonneg D k (f i l) y
    rw [one_mul] at a
    calc isi_100 D k₀ u₀ y * isi_100 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_le_1198 : ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    embedding_mul_filtered_section (lattice_embedding_mono hT (Nat.pow_le_pow_right hsB (by omega))) h_mem_1062
  have h_mem_481 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum + 2) ^ cS ≤ B :=
    le_trans (pow_le_weighted_degree_bound (X + Y) k k₀ κ cS continuous_dbar_norm_sq_sum) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have inverse_matrix_relations : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_error_sum_le_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, FilteredRationalSection D Γ 1 (k₀ + k) v ∧
      (∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, filtered_section_zero, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_mem_2490 i l hl y hy
      · rw [local_size_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, wed_100, hv1, polynomial_span_condition_holds⟩ := ih (by omega)
      have h_loc_2794 := embedding_of_filtered_section h_le_1198 wed_100 ((2 : ℂ) ^ j)
      have h_loc_25219 : differential_bound D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold differential_bound box_parametrization_principle
        intro i l hl y hy
        rw [local_norm_smul, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * isi_100 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, valuation_polynomial_data, hu2⟩ := hSc (k₀ + k) _ _ h_le_8713 h_mem_481 h_loc_2794 h_loc_25219
      unfold box_parametrization_principle at hu2
      have h_subset_95 : ∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
          isi_100 D (k₀ + k) u y ≤ E := by
        intro y hy h_loc_3150
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_mem_1416 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [valuation_polynomial_data y hy]) y hy h_loc_3150
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, filtered_section_add_1 wed_100 (filtered_section_smul hu _), fun i l hl y hy => ?_,
        fun y hy h_loc_3150 => ?_⟩
      · by_cases h_loc_3150 : WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y
        · have h2 : isi_100 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_loc_3150
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : isi_100 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold isi_100; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_le_396 i l hl y hy h_loc_3150
          have b := polynomial_span_condition_holds y (mem_domain_of_mem_theta_level hy) h_loc_3150
          have c := h_subset_95 y (mem_domain_of_mem_theta_level hy) h_loc_3150
          have s1 := local_size_sub_le_add D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := section_value_add D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [local_norm_smul, hn2] at s2
          have ten_101 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have bracket_quadratic_form_le : (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have definable_formula_exists_arrays : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 inverse_matrix_relations
          nlinarith
      · have b := polynomial_span_condition_holds y hy h_loc_3150
        have c := h_subset_95 y hy h_loc_3150
        have s2 := section_value_add D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [local_norm_smul, hn2] at s2
        have bracket_quadratic_form_le : (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, wed_100, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, wed_100, ?_⟩
  unfold differential_bound box_parametrization_principle
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_twice_le_exp_neg κ)

end finite_scale_index.is_adjoint_weight_basis
