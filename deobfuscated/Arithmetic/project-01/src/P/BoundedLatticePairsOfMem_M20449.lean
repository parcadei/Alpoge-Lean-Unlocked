import P.IsIntegralOfPrimeLocalTests_M62199
import P.HomogeneousEliminationData_M21129

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

variable {n : ℕ}

def local_section_value_2 (a : ℕ) {Z : CompactChartedSpace n} (Γ : Z.M → ℂ) (c : AnalyticLocalSection n Z.M) (y : E n) : ℂ := (exists_section_derivative_matrix (toP c y)).det ^ a * Γ (c.symm y)

def chart_polynomial_condition_1 (a : ℕ) (Z : CompactChartedSpace n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ x ∈ c.source ∧ analytic_at_point (local_section_value_2 a Γ c) (c x)

def bounded_lattice_pairs_of_mem {Y Z : CompactChartedSpace n} (π : Y.M → Z.M) (c' : AnalyticLocalSection n Y.M) (c : AnalyticLocalSection n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure Isc_100 (a : ℕ) (Z : CompactChartedSpace n) (Γ : Z.M → ℂ) (Y : CompactChartedSpace n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  analytic_germ_comparison_1 : chart_polynomial_condition_1 a Z Γ
  exists_chart_for_parameter_fiber : ∀ y : Y.M, bounded_lattice_pairs_of_mem π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : NonvanishingThetaIndex (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def chart_map_compatible (a : ℕ) {Z₀ Z : CompactChartedSpace n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c₀ ∧ differentiable_chart_transitions c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (exists_section_derivative_matrix (toP c (c (Φ x')))).det * ρ x' / (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det) x

def charted_operator_condition (Z : CompactChartedSpace n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ResidueBasisLifts μ c W x ∧
  local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, exists_simple_lie_algebra_realization k φ y = ∑ j, W y j * local_section_transform_3 Z.g c y j k
def real_valuation_condition_2 (Z : CompactChartedSpace n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, differentiable_chart_transitions c → x ∈ c.source →
  ResidueBasisLifts μ c (local_section_map w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, exists_simple_lie_algebra_realization k (f ∘ c.symm) (c x) = ∑ j, local_section_map w c (c x) j * local_section_transform_3 Z.g c (c x) j k

def uniform_coordinate_family_property (p : ∀ (n _a : ℕ) (Z : CompactChartedSpace n) (h_arg_6466 : Z.M → ℂ) (Y : CompactChartedSpace n) (h_arg_6281 : Y.M → Z.M) (h_arg_12459 : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : CompactChartedSpace n) (Γ : Z.M → ℂ) (Y : CompactChartedSpace n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), Isc_100 a Z Γ Y π Ω → p n a Z Γ Y π Ω

def polynomial_continuity_condition_5 : Prop := ∀ (n a : ℕ) (Z : CompactChartedSpace n) (Γ : Z.M → ℂ), chart_polynomial_condition_1 a Z Γ →
  (∀ (c : AnalyticLocalSection n Z.M) x, differentiable_chart_transitions c → x ∈ c.source → analytic_at_point (local_section_value_2 a Γ c) (c x) ∧ local_section_value_2 a Γ c (c x) ≠ 0 ∧
    (∀ c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c' → x ∈ c'.source → (exists_section_derivative_matrix (toP c (c x))).det = (exists_section_derivative_matrix (toP c' (c' x))).det *
      (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c' (c x))).det ∧ analytic_at_point (fun y => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = local_section_value_2 a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ analytic_at_point r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = local_section_value_2 a Γ c y) ∧
  ∀ Γ', chart_polynomial_condition_1 a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def binary_growth_bound_condition : Prop := ∀ (n a : ℕ) (Z : CompactChartedSpace n) (Γ : Z.M → ℂ), chart_polynomial_condition_1 a Z Γ →
  ∃ (Y : CompactChartedSpace n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), Isc_100 a Z Γ Y π Ω

def padic_subfield_polynomial_continuity : Prop := uniform_coordinate_family_property fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : AnalyticLocalSection n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ bounded_lattice_pairs_of_mem π c' c) ∧
  (∀ c' (c : AnalyticLocalSection n Z.M), bounded_lattice_pairs_of_mem π c' c → (differentiable_chart_transitions c → differentiable_chart_transitions c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ section_linearization c' z = section_linearization c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, ResidueBasisLifts μ c W (π y) → ResidueBasisLifts (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (continuous_linear_family_condition_1 μ → continuous_linear_family_condition_1 (μ ∘ π)) ∧ (continuous_linear_family_condition μ → continuous_linear_family_condition (μ ∘ π)) ∧ (charted_operator_condition Z μ → charted_operator_condition Y (μ ∘ π))) ∧
  ∀ (c : AnalyticLocalSection n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → AnalyticLocalSection n Y.M, (∀ i, bounded_lattice_pairs_of_mem π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def compact_chart_condition_1 : Prop := uniform_coordinate_family_property fun n a Z Γ Y π _ => ∀ (Z₀ : CompactChartedSpace n) Γ₀ (Y₀ : CompactChartedSpace n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  Isc_100 a Z₀ Γ₀ Y₀ π₀ Ω₀ → chart_map_compatible a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def residue_basis_lifts_under_chart_pullback : Prop := uniform_coordinate_family_property fun n a Z _ Y π _ => ∀ (Z₀ : CompactChartedSpace n) Γ₀ (Y₀ : CompactChartedSpace n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  Isc_100 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (chart_homeomorphism_compatibility Φ → chart_homeomorphism_compatibility Ψ) ∧ (chart_compatible Φ → chart_compatible Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, ResidueBasisLifts μ c W (Φ x) ∧ ResidueBasisLifts μ₀ (adjoin_generator_comparison Φ c) W x) →
      ∀ y, ∃ c W, ResidueBasisLifts (μ ∘ π) c W (Ψ y) ∧ ResidueBasisLifts (μ₀ ∘ π₀) (adjoin_generator_comparison Ψ c) W y

def chart_map_compatibility_transfer : Prop := ∀ (n a : ℕ) (Z₀ Z : CompactChartedSpace n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), chart_polynomial_condition_1 a Z₀ Γ₀ →
  chart_polynomial_condition_1 a Z Γ → (chart_homeomorphism_compatibility Φ → chart_map_compatible a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', chart_polynomial_condition_1 a Z₀ Γ₀' → chart_polynomial_condition_1 a Z Γ' → chart_map_compatible a Γ₀' Γ' Φ → chart_map_compatible a Γ₀ Γ Φ

def eventually_chart_map_compatible : Prop := ∀ n a : ℕ, finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, chart_polynomial_condition_1 a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : AnalyticLocalSection n (Z s).M) (c : ∀ t : O, AnalyticLocalSection n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ differentiable_chart_transitions c₀ ∧ (∀ t, differentiable_chart_transitions (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ local_section_value_2 a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, chart_map_compatible a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def realization_condition_1 : Prop := ∀ (n : ℕ) (Z₀ : CompactChartedSpace n), finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n) Φ μ,
  ChartwiseTriviality O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → ChartwiseTriviality O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : CompactChartedSpace n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → CompactChartedSpace n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), Isc_100 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, Isc_100 a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → ChartwiseTriviality O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def smooth_coordinate_condition_descent : Prop := uniform_coordinate_family_property fun _ _ Z _ Y π _ => ∀ μ, real_valuation_condition_2 Y (μ ∘ π) → real_valuation_condition_2 Z μ

variable {N : ℕ} {J : Type}

def chart_transform_compatibility (a e : ℕ) (G : J → GeneratedDegreeBound N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → GeneratedDegreeBound N) {Z : CompactChartedSpace n} (ε : Z.M → transform_compatible N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : AnalyticLocalSection n Z.M) p x, differentiable_chart_transitions c → HomogeneousEliminationData G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, local_section_value_2 a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (exists_polynomial_eval_sum_det p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def coordinate_model_condition : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → GeneratedDegreeBound N) (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N) γ, 0 < a → HomogeneousMetricData d G Z ε →
  ExponentialIntegrabilityBounds n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, chart_polynomial_condition_1 a Z Γ ∧ chart_transform_compatibility a e G γ ε Γ

def local_family_trivialization_exists : Prop := valued_derivation_principle fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def linear_family_condition_of_trivialization : Prop := valued_derivation_principle fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', ChartwiseTriviality O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → continuous_linear_family_condition (μ' t v - μ)

def chart_polynomial_condition_2 : Prop := valued_derivation_principle fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, chart_polynomial_condition_1 a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', ChartwiseTriviality O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → continuous_linear_family_condition (μ' t v - μ)) ∧
      ∀ t : O, chart_map_compatible a (Γ s) (Γ t) (Φ t)

def weighted_element_bound (n d a : ℕ) (θ : reindexed_weighted_element N J) : Prop := ∃ (m : ℕ) (𝒢 : ExteriorOperatorData n (Fin m → ℂ)) (Z Y : (J → GeneratedDegreeBound N) → CompactChartedSpace n)
  (ε : ∀ G, (Z G).M → transform_compatible N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, ProjectiveImageCriterion 𝒢 (Y G)), ∀ G, (∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N) (Γ' : Z'.M → ℂ), HomogeneousMetricData d G Z' ε' ∧ chart_polynomial_condition_1 a Z' Γ') →
    HomogeneousMetricData d G (Z G) (ε G) ∧ Isc_100 a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).exi_111 = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] analytic_parameter_space_3), (K G).P.IntegralDifferentialBasis b ∧
        ∀ ξ μ, bounded_algebraic_relation d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (completion_tuple b ((K G).translated_coordinate_estimate (μ ∘ π G))))

def weighted_family_principle (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (h_arg_3191 : reindexed_weighted_element N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : reindexed_weighted_element N J), 0 < a → weighted_element_bound n d a θ → q n N d a J θ

def bounded_weighted_element_exists : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : reindexed_weighted_element N J, weighted_element_bound n d a θ
def weighted_element_condition_at_zero : Prop := weighted_family_principle fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ CommutingNilpotentFamily n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪exists_rational_intertwiner_of_weight_vanishing d θ G t v, exists_rational_intertwiner_of_weight_vanishing d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪exi_110 (θ' t v), exi_110 (θ' t w)⟫_ℂ
def weighted_family_intertwiner_kernel_bounds : Prop := weighted_family_principle fun n _ d a _ _ θ => ∃ c, ProjectiveVarieties_1.IntertwinerKernelBounds n d a 0 c θ
def weighted_family_zero_level_condition : Prop := weighted_family_principle fun n _ d a _ _ θ => weighted_element_condition n d a 0 θ

structure AnalyticLatticeHypotheses : Prop extends LatticeSpanningWitness where
  (first_variable_not_mem_ideal : elimination_analytic_regularity) (exists_minor_with_bounded_coordinates_1 : analytic_regularity_condition_7) (log_product_ratio_le_matrix_bound : homogeneous_elimination_differential_condition) (sum_finite_place_le_height : elimination_differentiation_condition) (spanning_family_vanishing_criterion : exists_homogeneous_metric_data_3) (dedekind_integrality_condition_5 : elimination_derivative_condition) (box_residue : weighted_evaluation_condition)
  (AnalyticFieldExtension : implicit_function_with_positive_jacobian) (NumberFieldLinearAlgebra : eventually_unique_nearby_matching) (IntegralCoordinates_1 : chart_compatibility_of_local_smoothness) (AnalyticDerivative_2 : derivative_bound_condition_1) (AbsoluteValueDifferentiation : differential_generator_condition) (AnalyticPolynomialBounds : linear_independence_space) (LocalUnitEstimates : analytic_differential_condition)

structure PolynomialHeightCalculus : Prop extends AnalyticLatticeHypotheses where
  (singleton_height_bound_iff : binary_growth_bound_condition) (polynomial_differentiation_condition_1 : padic_subfield_polynomial_continuity) (is_adjoint_weight_basis : compact_chart_condition_1) (polynomial_differential_condition_15 : residue_basis_lifts_under_chart_pullback) (PolynomialSpecialization_18 : chart_map_compatibility_transfer) (PolynomialLimits : realization_condition_1) (mv_polynomial_differential_condition : smooth_coordinate_condition_descent)
  (AnalyticPolynomials_1 : coordinate_model_condition) (AnalyticRegularity_1 : chart_polynomial_condition_2)

structure WronskianHeightCriteria : Prop where
  eventually_zero_of_wronskian_eq_zero : DifferentialHypotheses → polynomial_continuity_condition_5
  singleton_height_bound_iff : DifferentialHypotheses → polynomial_continuity_condition_5 → binary_growth_bound_condition
  polynomial_differentiation_condition_1 : DifferentialHypotheses → padic_subfield_polynomial_continuity
  is_adjoint_weight_basis : DifferentialHypotheses → polynomial_continuity_condition_5 → padic_subfield_polynomial_continuity → compact_chart_condition_1
  polynomial_differential_condition_15 : DifferentialHypotheses → padic_subfield_polynomial_continuity → residue_basis_lifts_under_chart_pullback
  PolynomialSpecialization_18 : DifferentialHypotheses → polynomial_continuity_condition_5 → chart_map_compatibility_transfer
  polynomial_differential_condition_11 : DifferentialHypotheses → polynomial_continuity_condition_5 → eventually_chart_map_compatible
  PolynomialLimits : DifferentialHypotheses → padic_subfield_polynomial_continuity → residue_basis_lifts_under_chart_pullback → realization_condition_1
  mv_polynomial_differential_condition : DifferentialHypotheses → padic_subfield_polynomial_continuity → smooth_coordinate_condition_descent
  AnalyticPolynomials_1 : AnalyticLatticeHypotheses → coordinate_model_condition
  DedekindArithmetic_10 : AnalyticLatticeHypotheses → local_family_trivialization_exists
  AnalyticDerivatives_5 : AnalyticLatticeHypotheses → linear_family_condition_of_trivialization
  AnalyticRegularity_1 : AnalyticLatticeHypotheses → coordinate_model_condition → local_family_trivialization_exists → linear_family_condition_of_trivialization → chart_map_compatibility_transfer → eventually_chart_map_compatible → realization_condition_1 → chart_polynomial_condition_2
  PolynomialSubstitution_17 : PolynomialHeightCalculus → bounded_weighted_element_exists
  matrix_of_continuous_polynomial : PolynomialHeightCalculus → weighted_element_condition_at_zero
  ValuationRestriction : PolynomialHeightCalculus → weighted_element_condition_at_zero → weighted_family_intertwiner_kernel_bounds
  FieldCoordinateFamilies : PolynomialHeightCalculus → weighted_family_zero_level_condition

theorem AnalyticMinorHypotheses.analytic_lattice_of_minors_and_spanning (R : AnalyticMinorHypotheses) (o : LatticeSpanningWitness) : AnalyticLatticeHypotheses :=
  have co := R.dedekind_integrality_condition_5 R.LocalUnitEstimates
  have eigenvalue_valuation_eq_of_integral_left_mul := R.box_residue R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height co
  have cl := R.IntegralCoordinates_1 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1
  ⟨o, R.first_variable_not_mem_ideal, R.exists_minor_with_bounded_coordinates_1, R.log_product_ratio_le_matrix_bound, R.sum_finite_place_le_height, R.spanning_family_vanishing_criterion R.LocalUnitEstimates R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height, co, eigenvalue_valuation_eq_of_integral_left_mul, R.AnalyticFieldExtension, R.NumberFieldLinearAlgebra, cl,
    R.AnalyticDerivative_2 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height co eigenvalue_valuation_eq_of_integral_left_mul (R.RationalMatrixApproximation R.exists_minor_with_bounded_coordinates_1 cl), R.AbsoluteValueDifferentiation R.first_variable_not_mem_ideal (R.AnalyticMatrixFamily R.first_variable_not_mem_ideal), R.AnalyticPolynomialBounds R.LocalUnitEstimates R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height, R.LocalUnitEstimates⟩

theorem WronskianHeightCriteria.rational_matrix_bound_base (R : WronskianHeightCriteria) (o : AnalyticLatticeHypotheses) (a : ℕ) (ha : 0 < a) : ProjectiveVarieties_1.rational_matrix_bound a 0 := by
  intro N n d J _
  have c : DifferentialHypotheses := o.toLatticeSpanningWitness.toExtendedDifferentialHypotheses.toDifferentialHypotheses
  have wei_121 := R.eventually_zero_of_wronskian_eq_zero c
  have twm_100 := R.polynomial_differentiation_condition_1 c
  have valuation_seven_and_six_sevenths := R.PolynomialLimits c twm_100 (R.polynomial_differential_condition_15 c twm_100)
  have w : PolynomialHeightCalculus := ⟨o, R.singleton_height_bound_iff c wei_121, twm_100, R.is_adjoint_weight_basis c wei_121 twm_100, R.polynomial_differential_condition_15 c twm_100, R.PolynomialSpecialization_18 c wei_121, valuation_seven_and_six_sevenths, R.mv_polynomial_differential_condition c twm_100, R.AnalyticPolynomials_1 o,
    R.AnalyticRegularity_1 o (R.AnalyticPolynomials_1 o) (R.DedekindArithmetic_10 o) (R.AnalyticDerivatives_5 o) (R.PolynomialSpecialization_18 c wei_121) (R.polynomial_differential_condition_11 c wei_121) valuation_seven_and_six_sevenths⟩
  obtain ⟨θ, hθ⟩ := R.PolynomialSubstitution_17 w n N d a J
  obtain ⟨κ, hκ⟩ := R.ValuationRestriction w (R.matrix_of_continuous_polynomial w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.FieldCoordinateFamilies w n N d a J θ ha hθ⟩

end ProjectiveVarieties_1.centralizes_rational_vector
