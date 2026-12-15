import P.DisjointAverageNormDistBounds_M52385

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def DifferentialHeightData {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def real_matrix_of_int {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def witt_lift_scale (τ : WittCoordinateLift g) : ℝ := ∑ i, (τ i i).im
def perturbed_intersection_bound (X Y : Set (WittCoordinateLift g)) : Set (Set (WittCoordinateLift g)) :=
  {Z | (∃ γ : GermExpressionBound g, Z = arithmeticAction_1 γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def coordinate_degree_condition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), DifferentialHeightData c Q χ → Q.PosDef ∧ DifferentialHeightData c' Q⁻¹ fun i => (χ i)⁻¹
def paired_coordinate_locus_1 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), DifferentialHeightData c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def TypeARootRelations : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → DifferentialHeightData c Q χ → (∀ c', 0 < c' → c' ≤ c → DifferentialHeightData c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), DifferentialHeightData c Q' χ' →
    DifferentialHeightData (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    DifferentialHeightData c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def binary_relation_polynomials : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : WittCoordinateLift g, Med_100 c τ →
  DifferentialHeightData c' (finite_type_of_open_fiber_point τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(complex_of_rooted_direction_system τ + aeval_zero_of_universal_vanishing (τ.map im)) i j| ≤ 1
def obs_100 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), DifferentialHeightData c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((real_matrix_of_int A)ᵀ * Q * real_matrix_of_int A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (real_matrix_of_int A)ᵀ * Q ∈ Submodule.span ℝ (real_matrix_of_int '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def multivariate_equation_condition : Prop := coefficientNorm_1 → period_coordinate_list → lie_trace_nondegeneracy → coordinate_degree_condition → TypeARootRelations → binary_relation_polynomials → obs_100 → unlikely_intersection_height_bound
def DominatesAckermann : Prop := ∀ g (c : ℝ), 0 < c → {γ : GermExpressionBound g | ∃ τ, Med_100 c τ ∧ Med_100 c (arithmeticAction_1 γ.1 τ)}.Finite
def LieComparisonWitness : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : GermExpressionBound g, ∀ τ,
    arithmeticAction_1 γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : WittCoordinateLift g), 0 < c' → c' ≤ c → Med_100 c τ → Med_100 c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : WittCoordinateLift g | Med_100 c τ ∧ witt_lift_scale τ ≤ R}) ∧
  (∀ K ⊆ exi_130 g, IsCompact K → ∃ (c : ℝ) (G : Finset (GermExpressionBound g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, Med_100 c (arithmeticAction_1 γ.1 τ)) ∧
  ∀ τ ∈ exi_130 g, ∃ O K : Set (WittCoordinateLift g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ exi_130 g ∧ O ∩ exi_130 g ⊆ K
def multivariate_polynomial_hypothesis_2 : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N ∧ ∃ τ, Med_100 c τ ∧ lie_subspace_compatible 𝔩 τ}.Finite
def multivariate_relation_bound_1 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : upper_half_plane_relation g ℝ), lie_subspace_compatible 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (finite_type_of_open_fiber_point τ₀)⁻¹ * zᵀ * finite_type_of_open_fiber_point τ₀ * toR A = toR A * ((finite_type_of_open_fiber_point τ₀)⁻¹ * zᵀ * finite_type_of_open_fiber_point τ₀)) ∧
  ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, (finite_type_of_open_fiber_point τ)⁻¹ * zᵀ * finite_type_of_open_fiber_point τ = (finite_type_of_open_fiber_point τ₀)⁻¹ * zᵀ * finite_type_of_open_fiber_point τ₀
def multivariate_polynomial_data_condition : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → lie_subspace_compatible 𝔩 τ₀ → (perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) {τ | Med_100 c τ}).Finite
def mv_polynomial_elimination_property : Prop := ∀ g (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ →
  (∀ K ⊆ exi_130 g, IsCompact K → (perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (GermExpressionBound g),
  (∀ τ ∈ exi_130 g, τ ∈ closure (mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) → τ ∈ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) ∧
  (∀ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' → analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' ⊆ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) → ∃ γ ∈ Γ, analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' ⊆ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)
def exists_general_position_point_in_open : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (WittCoordinateLift g)), lie_subspace_compatible 𝔩 τ₀ → IsOpen O → (O ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, ∀ γ : GermExpressionBound g,
    arithmeticAction_1 γ.1 τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ → arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀

end SiegelGeometry
