import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ValuationNeighborhoodCondition_M17130
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def intermediate_field_specialization_principle : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def specialization_finrank_bound_1 : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : PairedCoordinateIndices g M m) t, ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def embedding_conjugacy_condition : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ finite_place_sum T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : holds_for_admissible_forms.BlockNormalFormConditions (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    ClosedProjectiveEmbedding J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = complexify_polynomial_1 (rename_option_variables J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : divisor_section_space_1 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      holds_for_admissible_forms.residue_weighted_subobject (Q.P k) (bounded_weighted_family_estimate fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[matrix_submodule T] L) k, σ (b k) ≠ b k → ∃ x ∈ divisor_section_space_1 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * eval_int_mv_polynomial T J) ^ i
def arithmetic_family_specialization_finrank_bound : Prop := ∀ g M m n, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    AuxiliaryPolynomialBounds I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = bounded_weighted_family_estimate (fun i => val ev (T i)) ∧ affine_height_le_of_pullback_vanishes p.2 = τ ∧ homogeneous_quotient_span_eq_iff p.2 = τ' ∧ p.2.2 = S
def number_field_height_condition_12 : Prop := ∀ g M m n, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → conjugate_point_bound c Y 𝒮
def doubled_coordinate_condition : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition_1 g L), ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.AffineRelationSystem I c₀ l ξ →
  (∀ k, G.ζ k ∈ mem_valuation_subring_of_over T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ mem_valuation_subring_of_over T ∧ 2 ^ g * N * G.U' a ∈ mem_valuation_subring_of_over T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) ∧ ∀ i, finite_place_sum T (x i) (X ^ c) (2 ^ X ^ c)
def intermediate_field_condition_11 : Prop := ∀ g M m n, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition_1 g L), ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.AffineRelationSystem I c₀ l ξ →
  FiniteDimensional (matrix_submodule T) (G.K T ξ) ∧ Module.finrank (matrix_submodule T) (G.K T ξ) ≤ (X + l) ^ c

end SiegelGeometry.weighted_degree_sequence_condition
