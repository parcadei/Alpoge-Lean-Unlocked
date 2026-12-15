import P.ExistsRingMapsWithNilpotentImages_M58304
import P.FiniteVariableFamily_M33543
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_model_condition : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, cartier_operator_of_perfect_field z ∈ Submodule.span ℚ (cartier_operator_of_perfect_field '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def polynomial_model_bound : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → HomogeneousDerivationPolynomial g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → group_map_condition y → 2 ≤ B → (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data (B ^ (k + 1)) (y γ)) →
  ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ φ : HomogeneousDerivationPolynomial g ℤ →+ HomogeneousDerivationPolynomial g ℤ,
    (∀ γ, Isr_100 l (φ (y γ))) ∨ IsFractionFieldImage K c fun γ => Isr_100 l (φ (y γ))
def germ_derivation_real_span_condition : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G) (y : HomogeneousDerivationPolynomial g ℤ) (B : ℝ), 2 ≤ B →
  has_normalized_inverse_data B y → (∀ a ∈ A, has_normalized_inverse_data B (σ a).1 ∧ has_normalized_inverse_data B (σ a)⁻¹.1 ∧ has_normalized_inverse_data B (σ' a).1 ∧ has_normalized_inverse_data B (σ' a)⁻¹.1) →
  (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) ∧ has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ)) ∧
    has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, GeneratedSublattice A c (w i)) ∧
    LinearIndependent ℝ (fun i => etale_solution_span_pow (germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      etale_solution_span_pow (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) ∈ real_span_of_lattice (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹)
def polynomial_reduction_condition_5 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ exi_130 g, ∃ H : HomogeneousDerivationPolynomial g ℝ, H.PosDef ∧
  (∀ y z, derivation_pairing y (lattice_theta_summand (complex_of_rooted_direction_system τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (B ^ 2) H ∧ has_normalized_inverse_data (B ^ 2) H⁻¹) ∧
  ∀ A B : upper_half_plane_relation g ℝ, (fun p : power_series_order_ideal g × power_series_order_ideal g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ * J (Fin g) ℝ).trace
def polynomial_determinant_condition_1 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, lie_subspace_compatible 𝔩 τ → HomogeneousMetricData 𝔩 N v → DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ) (etale_solution_span_pow v) = 0 ∧
  (∀ y, derivation_pairing (y * etale_solution_span_pow v - etale_solution_span_pow v * y) (lattice_theta_summand (complex_of_rooted_direction_system τ) (y * etale_solution_span_pow v - etale_solution_span_pow v * y)) ≤ 4 * N ^ 2 * derivation_pairing y (lattice_theta_summand (complex_of_rooted_direction_system τ) y)) ∧
  (∀ B, 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * N * B ^ 4) v) ∧ (∀ x, DomainScaleBound x x (etale_solution_span_pow v) = 0 → x ∈ derivation_residue_set 𝔩.normalizer) ∧
  ∀ (α : GermExpressionBound g) h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425 → HomogeneousMetricData h_arg_6425 N (germ_derivation_polynomial α * v * germ_derivation_polynomial α⁻¹)
def commutation_or_bounded_common_multiple : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → HomogeneousDerivationPolynomial g ℤ) (B : ℝ), lie_subspace_compatible 𝔩 τ → HomogeneousMetricData 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, has_normalized_inverse_data B (x i)) → LinearIndependent ℝ (fun i => etale_solution_span_pow (x i)) →
  Stab (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) (Set.range x) → (∀ y ∈ real_span_of_lattice (Set.range x), y * etale_solution_span_pow v = etale_solution_span_pow v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Isr_100 l (x i * v - v * x i)) → l ∣ m
def polynomial_normalization_condition : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, Inv_100 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, HomogeneousMonomialCircuit (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, lie_subspace_compatible 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : HomogeneousDerivationPolynomial g ℤ), (∀ γ, Isr_100 l (germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def core_or_bounded_common_multiple : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  Inv_100 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → HomogeneousMonomialCircuit (ρ false) A B → has_normalized_inverse_data B (is_term_add ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PlaceSpecialization ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, lie_subspace_compatible 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, Isr_100 l (is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def arithmetic_polynomial_condition_13 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 𝔥 h_arg_9587 (N : ℕ), Inv_100 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, root_coordinate_condition 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → root_coordinate_condition h_arg_9587 (τ false) → subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N →
  lie_subspace_compatible h_arg_9587 (s false) → projective_point_field_condition (s false) ((N + 2) ^ c)

end SiegelGeometry.weighted_degree_sequence_condition
