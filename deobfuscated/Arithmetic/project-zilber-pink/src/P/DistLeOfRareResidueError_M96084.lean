import P.MemRelationWitnessSubsetsIff_M21679
import P.ExistsBoundedAnnihilatorOfAeval_M17741

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open Matrix Complex

def admissible_witt_coordinate {g : ℕ} (τ : WittCoordinateLift g) : Prop := τ ∈ exi_130 g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def dist_le_of_rare_residue_error (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def reduced_period_matrix_criterion : Prop := ∀ g, (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, admissible_witt_coordinate (arithmeticAction_1 γ.1 τ)) ∧ ∀ τ : WittCoordinateLift g, admissible_witt_coordinate τ → Med_100 (1 / dist_le_of_rare_residue_error g) τ

def finite_index_bound_1 (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def projective_index_bound (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def residue_error_degree_bound (g : ℕ) : ℕ := 2 * projective_index_bound g (dist_le_of_rare_residue_error g) * (2 * finite_index_bound_1 g (dist_le_of_rare_residue_error g))
def bound_in_genus (g : ℕ) : ℕ := 2 * (4 * g + 3) * dist_le_of_rare_residue_error g ^ 2 + 1
def orbit_pair_weight (g : ℕ) : ℕ := ((2 * bound_in_genus g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * bound_in_genus g) ^ 2) ^ g) + 16
def le_chain_index (g : ℕ) : ℕ := 2 * bound_in_genus g * (orbit_pair_weight g).factorial
def degree_chain_index_product (g n : ℕ) : ℕ := residue_error_degree_bound g * le_chain_index g * finite_index_bound_1 g n
def exists_approx_of_decomposition_invariant (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def reduced_period_bounds_and_product_decay (g M n : ℕ) : Prop := ∀ τ : WittCoordinateLift g, Med_100 (1 / n) τ → (∃ i, 1 / (exists_approx_of_decomposition_invariant g n : ℝ) ≤ ‖number_field_evaluation_estimate M τ i‖) ∧
  (∀ i, ‖number_field_evaluation_estimate M τ i‖ ≤ exists_approx_of_decomposition_invariant g n) ∧
  ∀ T ∈ relation_witness_subsets g M, ‖∏ i ∈ T, number_field_evaluation_estimate M τ i‖ ≤ exists_approx_of_decomposition_invariant g n * Real.exp (-(1 / (exists_approx_of_decomposition_invariant g n : ℝ) * ∑ i, (τ i i).im))

def arithmetic_polynomial_condition_12 : Prop := ∀ g n M, 0 < n → 0 < M → degree_chain_index_product g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (relation_witness_subsets g M) ∧ reduced_period_bounds_and_product_decay g M n

def galois_transport_of_level_values_up_to_scalar : Prop := ∀ g L, 0 < L → residue_error_degree_bound g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ exi_130 g, ∃ τ' ∈ exi_130 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : power_series_order_ideal g → ℤ, σ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (y i : ℚ) / L) =
      κ * exists_rational_intertwiner_of_weight_vanishing τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def growth_comparison_condition (norm_kronecker_eq_mul : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < norm_kronecker_eq_mul g ∧ ∀ M, 0 < M → norm_kronecker_eq_mul g ∣ M →
  ∀ (τ : WittCoordinateLift g) (k : finite_place_chordal_distance_properties.Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k),
    finite_place_chordal_distance_properties.GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def degree_relation_condition (norm_kronecker_eq_mul : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < norm_kronecker_eq_mul g ∧ ∀ M, 0 < M → norm_kronecker_eq_mul g ∣ M →
  (∀ f : Option (Option (holds_for_admissible_forms.right_index_finset g)) → FiniteRelationWitnesses g M, ∃ R : MvPolynomial (Option (Option (holds_for_admissible_forms.right_index_finset g))) ℤ, R ≠ 0 ∧
    scalar_extension_condition_1.ClosedProjectiveEmbedding R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ exi_130 g, MvPolynomial.aeval (fun o => s * number_field_evaluation_estimate M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → FiniteRelationWitnesses g M) (f : Option (holds_for_admissible_forms.right_index_finset g) → FiniteRelationWitnesses g M), ∃ R : MvPolynomial (Option (Option (holds_for_admissible_forms.right_index_finset g))) ℤ, R ≠ 0 ∧
    scalar_extension_condition_1.ClosedProjectiveEmbedding R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ exi_130 g, MvPolynomial.aeval (fun o : Option (Option (holds_for_admissible_forms.right_index_finset g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => holds_for_admissible_forms.lifted_complex_coordinate τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * number_field_evaluation_estimate M τ (f i)) R = 0

theorem residue_error_bound_pos (g : ℕ) : 0 < dist_le_of_rare_residue_error g := by unfold dist_le_of_rare_residue_error; positivity

theorem number_field_constant_pos_1 (g : ℕ) : 0 < residue_error_degree_bound g := by unfold residue_error_degree_bound projective_index_bound finite_index_bound_1; positivity

theorem polynomial_degree_constant_pos (g n : ℕ) : 0 < degree_chain_index_product g n := by
  have := number_field_constant_pos_1 g
  unfold degree_chain_index_product le_chain_index bound_in_genus finite_index_bound_1; positivity

end SiegelGeometry.N
