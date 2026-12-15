import P.PairedRepresentationBounds_M00384
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def group_map_condition {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def cartier_operator_of_perfect_field {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def bounded_word_polynomial_nonvanishing : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → group_map_condition y → P.totalDegree ≤ m → (∃ γ, eval (cartier_operator_of_perfect_field (y γ)) P ≠ 0) →
    ∃ γ, GeneratedSublattice A ((m + 1) ^ Fintype.card p) γ ∧ eval (cartier_operator_of_perfect_field (y γ)) P ≠ 0
def bounded_idempotent_decomposition_exists : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), group_map_condition y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def signed_level_modular_matrix_condition : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → group_map_condition y → ∃ w : Fin K → G,
    (∀ j, GeneratedSublattice A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, cartier_operator_of_perfect_field (y γ) ∈ Submodule.span ℚ ((fun j => cartier_operator_of_perfect_field (y (w j))) '' s)
def modular_matrix_of_filtration_and_measure : Prop := bounded_word_polynomial_nonvanishing → bounded_idempotent_decomposition_exists → signed_level_modular_matrix_condition
def polynomial_expansion_property_2 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, cartier_operator_of_perfect_field z ∈ Submodule.span ℚ (cartier_operator_of_perfect_field '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def prime_power_residue_ring : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → HomogeneousDerivationPolynomial g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → group_map_condition y → 2 ≤ B → (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data (B ^ (k + 1)) (y γ)) →
  ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ φ : HomogeneousDerivationPolynomial g ℤ →+ HomogeneousDerivationPolynomial g ℤ,
    (∀ γ, Isr_100 l (φ (y γ))) ∨ IsFractionFieldImage K c fun γ => Isr_100 l (φ (y γ))
def prime_power_residue_ring_of_expansion : Prop := signed_level_modular_matrix_condition → polynomial_expansion_property_2 → prime_power_residue_ring
def polynomial_family_property_1 : Prop := ∀ g, (∀ γ δ : GermExpressionBound g, germ_derivation_polynomial (γ * δ) = germ_derivation_polynomial γ * germ_derivation_polynomial δ) ∧ germ_derivation_polynomial (1 : GermExpressionBound g) = 1 ∧
  (∀ γ : GermExpressionBound g, congruent_at_prime 4 γ.1 1 → Isr_100 4 (germ_derivation_polynomial γ - 1)) ∧ (∀ x : upper_half_plane_relation g ℤ, etale_solution_span_pow (is_term_add x) = is_term_add (toR (exists_derivation_over_algebraic_extension x))) ∧
  (∀ x : upper_half_plane_relation g ℝ, (is_term_add x).map ofReal = is_term_add (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : HomogeneousDerivationPolynomial g R) A, cont_diff_at_complex_linear_apply (y * z) A = cont_diff_at_complex_linear_apply y (cont_diff_at_complex_linear_apply z A)) ∧
    (∀ y z : HomogeneousDerivationPolynomial g R, (∀ A, cont_diff_at_complex_linear_apply y A = cont_diff_at_complex_linear_apply z A) → y = z) ∧ (∀ x A : upper_half_plane_relation g R, cont_diff_at_complex_linear_apply (is_term_add x) A = x * A - A * x) ∧
    (∀ (γ : GermExpressionBound g) (A : upper_half_plane_relation g R), cont_diff_at_complex_linear_apply ((germ_derivation_polynomial γ).map (Int.cast : ℤ → R)) A = period_relation_action R γ A ∧
      (germ_derivation_polynomial γ).map (Int.cast : ℤ → R) * is_term_add A = is_term_add (period_relation_action R γ A) * (germ_derivation_polynomial γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : upper_half_plane_relation g R →ₗ[R] HomogeneousDerivationPolynomial g R, ∀ x, φ x = is_term_add x) ∧
    (∀ x y : upper_half_plane_relation g R, is_term_add (x * y - y * x) = is_term_add x * is_term_add y - is_term_add y * is_term_add x) ∧
    ∀ a : upper_half_plane_relation g R, a * a = -1 → DomainScaleBound a a * (DomainScaleBound a a ^ 2 + 4) * (DomainScaleBound a a ^ 2 + 16) = 0
def polynomial_relation_condition_16 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G) (y : HomogeneousDerivationPolynomial g ℤ) (B : ℝ), 2 ≤ B →
  has_normalized_inverse_data B y → (∀ a ∈ A, has_normalized_inverse_data B (σ a).1 ∧ has_normalized_inverse_data B (σ a)⁻¹.1 ∧ has_normalized_inverse_data B (σ' a).1 ∧ has_normalized_inverse_data B (σ' a)⁻¹.1) →
  (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) ∧ has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ)) ∧
    has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (germ_derivation_polynomial (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, GeneratedSublattice A c (w i)) ∧
    LinearIndependent ℝ (fun i => etale_solution_span_pow (germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      etale_solution_span_pow (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) ∈ real_span_of_lattice (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹)
def polynomial_relation_of_family : Prop := polynomial_family_property_1 → polynomial_relation_condition_16
def polynomial_system_reduction_1 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def FiniteVariableFamily (g : ℕ) (R : Type) [CommRing R] : HomogeneousDerivationPolynomial g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def derivation_pairing {R : Type} [CommRing R] (y z : HomogeneousDerivationPolynomial g R) : R := (y * FiniteVariableFamily g R * zᵀ * FiniteVariableFamily g R).trace
def lattice_theta_summand (a : upper_half_plane_relation g ℝ) : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ) := 1 + (1 / 24 : ℝ) • (DomainScaleBound a a ^ 2 * (DomainScaleBound a a ^ 2 + 16))
def exists_pos_def_pairing_matrix : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ exi_130 g, ∃ H : HomogeneousDerivationPolynomial g ℝ, H.PosDef ∧
  (∀ y z, derivation_pairing y (lattice_theta_summand (complex_of_rooted_direction_system τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (B ^ 2) H ∧ has_normalized_inverse_data (B ^ 2) H⁻¹) ∧
  ∀ A B : upper_half_plane_relation g ℝ, (fun p : power_series_order_ideal g × power_series_order_ideal g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ * J (Fin g) ℝ).trace
def polynomial_filtration_of_coeff_norm_and_family : Prop := coefficientNorm_1 → polynomial_family_property_1 → exists_pos_def_pairing_matrix
def finite_variable_elimination_condition : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, lie_subspace_compatible 𝔩 τ → HomogeneousMetricData 𝔩 N v → DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ) (etale_solution_span_pow v) = 0 ∧
  (∀ y, derivation_pairing (y * etale_solution_span_pow v - etale_solution_span_pow v * y) (lattice_theta_summand (complex_of_rooted_direction_system τ) (y * etale_solution_span_pow v - etale_solution_span_pow v * y)) ≤ 4 * N ^ 2 * derivation_pairing y (lattice_theta_summand (complex_of_rooted_direction_system τ) y)) ∧
  (∀ B, 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * N * B ^ 4) v) ∧ (∀ x, DomainScaleBound x x (etale_solution_span_pow v) = 0 → x ∈ derivation_residue_set 𝔩.normalizer) ∧
  ∀ (α : GermExpressionBound g) h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425 → HomogeneousMetricData h_arg_6425 N (germ_derivation_polynomial α * v * germ_derivation_polynomial α⁻¹)
def polynomial_elimination_of_filtration : Prop := coefficientNorm_1 → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → polynomial_family_property_1 → exists_pos_def_pairing_matrix → finite_variable_elimination_condition
def finite_variable_polynomial_degree_condition : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → HomogeneousDerivationPolynomial g ℤ) (B : ℝ), lie_subspace_compatible 𝔩 τ → HomogeneousMetricData 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, has_normalized_inverse_data B (x i)) → LinearIndependent ℝ (fun i => etale_solution_span_pow (x i)) →
  Stab (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) (Set.range x) → (∀ y ∈ real_span_of_lattice (Set.range x), y * etale_solution_span_pow v = etale_solution_span_pow v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Isr_100 l (x i * v - v * x i)) → l ∣ m
def polynomial_fiber_condition_3 : Prop := polynomial_system_reduction_1 → exists_pos_def_pairing_matrix → finite_variable_elimination_condition → finite_variable_polynomial_degree_condition
def lattice_span_invariance_condition : Prop := ∀ g, (∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * complex_of_rooted_direction_system τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯, Inv_100 ρ 𝒯 → Inv_100 ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ exi_130 g}) ∧
    ∀ i j (Λ : Set (HomogeneousDerivationPolynomial g ℤ)), (∀ γ, ∀ y ∈ Λ, germ_derivation_polynomial (ρ j γ) * y * germ_derivation_polynomial (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      DomainScaleBound (complex_of_rooted_direction_system (τ j)) (complex_of_rooted_direction_system (τ i)) (etale_solution_span_pow y) ∈ real_span_of_lattice Λ → ∀ γ, DomainScaleBound (complex_of_rooted_direction_system (τ j)) (complex_of_rooted_direction_system (τ i)) (etale_solution_span_pow (germ_derivation_polynomial (ρ j γ) * y * germ_derivation_polynomial (ρ i γ)⁻¹)) ∈ real_span_of_lattice Λ
def polynomial_elimination_of_matrix_nondegeneracy : Prop := coefficientNorm_1 → nondegenerate_matrix_conditions → polynomial_family_property_1 → lattice_span_invariance_condition
def Core {G : Type} [Group G] (σ : G →* GermExpressionBound g) (𝔥 : Lie g) (τ : WittCoordinateLift g) : Prop :=
  ∃ x : upper_half_plane_relation g ℝ, PlaceSpecialization x ∧ (∀ γ, period_relation_action ℝ (σ γ) x ∈ derivation_residue_set 𝔥.normalizer) ∧ x * complex_of_rooted_direction_system τ ≠ complex_of_rooted_direction_system τ * x
def HomogeneousMonomialCircuit {G : Type} [Group G] (σ : G →* GermExpressionBound g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, has_normalized_inverse_data B (σ a).1 ∧ has_normalized_inverse_data B (σ a)⁻¹.1
def maximal_valuation_difference : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, Inv_100 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, HomogeneousMonomialCircuit (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, lie_subspace_compatible 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : HomogeneousDerivationPolynomial g ℤ), (∀ γ, Isr_100 l (germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def finite_variable_polynomial_coefficient_condition : Prop := coefficientNorm_1 → polynomial_family_property_1 → polynomial_relation_condition_16 → finite_variable_elimination_condition → finite_variable_polynomial_degree_condition → lattice_span_invariance_condition → maximal_valuation_difference
def has_prescribed_valuation_weights_1 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  Inv_100 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → HomogeneousMonomialCircuit (ρ false) A B → has_normalized_inverse_data B (is_term_add ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PlaceSpecialization ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, lie_subspace_compatible 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, Isr_100 l (is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def prescribed_valuation_weights_of_polynomial_data : Prop := coefficientNorm_1 → polynomial_family_property_1 → polynomial_relation_condition_16 → finite_variable_elimination_condition → finite_variable_polynomial_degree_condition → has_prescribed_valuation_weights_1
def number_field_polynomial_height_condition_6 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 𝔥 h_arg_9587 (N : ℕ), Inv_100 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, root_coordinate_condition 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → root_coordinate_condition h_arg_9587 (τ false) → subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N →
  lie_subspace_compatible h_arg_9587 (s false) → projective_point_field_condition (s false) ((N + 2) ^ c)
def polynomial_height_from_coefficient_norm : Prop := coefficientNorm_1 → nondegenerate_matrix_conditions → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → small_range_lie_subspace_laws → continuous_polynomial_condition_36 → minimal_prime_count_and_generator_bounds → number_field_polynomial_height_condition_6
end SiegelGeometry.weighted_degree_sequence_condition
