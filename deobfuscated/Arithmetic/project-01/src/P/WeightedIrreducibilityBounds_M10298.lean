import P.NumberFieldCoordinateConditions_M62711
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open Module Matrix
open Fintype (card)
section differential_membership_iff
variable {ι κ T Z : Type}
def polynomial_evaluation_space (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => compare_compatible_matrix_images e (y z) w)
def exi_111 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (polynomial_evaluation_space e fun z : S => y z)
def indexed_univariate_polynomial (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := exists_ring_model_of_product_independence (x p.1) (s ∘ x p.2)
def HasBoundedRelationComplexity {r : ℕ} (v : TorsionActionCompatibility) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (sum_sq_norm_inner_matrix_mul_vec_eq v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : TorsionActionCompatibility) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def EvenAutomorphicFunctionConditions (k : LevelFieldConditions) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : TorsionActionCompatibility) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def bounded_degree_locus (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : OrthogonalTripotentDecomposition e ι, (∀ a ∈ S, p ⬝ᵥ compare_compatible_matrix_images e (y a) = 0) → p ⬝ᵥ compare_compatible_matrix_images e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := exists_ring_model_of_product_independence (compare_compatible_matrix_images a (y (n • z))) (compare_compatible_matrix_images b (y z))
omit [Fintype ι] in
def frame_kernel_comparison (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = polynomial_evaluation_space (a * 4 ^ ν + b) y
def coefficient_bound_of_algebraic_independence (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def BoundedAdicLifting (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ is_algebraic_of_mem_adjoin_1 (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def automorphism_preserves_coordinates_on (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, HomogeneousEliminationData (s ∘ x a) (M *ᵥ x a)
def coordinate_expansion_condition (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, is_algebraic_of_mem_adjoin_1 x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def WeightedIrreducibilityBounds (k : LevelFieldConditions) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ exists_ring_realization_of_stabilizer (ht ∘ x) a + U
end differential_membership_iff

def irreducibility_number_field_prime_condition : Prop := ∀ (v : TorsionActionCompatibility) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ HasBoundedRelationComplexity v A + HasBoundedRelationComplexity v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def prime_splitting_condition : Prop := ∀ (F : LevelFieldConditions) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, LocalAutomorphismCompatibility F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → TorsionActionCompatibility), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, HasBoundedRelationComplexity (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : TorsionActionCompatibility), (∀ z, v z = ‖φ z‖) → HasBoundedRelationComplexity v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def prime_distribution_condition_2 : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def prime_ramification_condition : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < exi_111 e y S ∧ exi_111 e y S ≤ exi_111 (e + 1) y S ∧ exi_111 e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * exi_111 (k₀ + i * m + m) y S ≤ (N + 1) * exi_111 (k₀ + i * m) y S)
def prime_decomposition_property : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : TorsionActionCompatibility) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ polynomial_evaluation_space (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ polynomial_evaluation_space t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (sum_sq_norm_inner_matrix_mul_vec_eq v (P (z' i)) * sum_sq_norm_inner_matrix_mul_vec_eq v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ congruent_at_prime v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + exi_111 k y S - r) * -Real.log (v ϖ) ≤ HasBoundedRelationComplexity v (of fun i l => g l (z i)) + HasBoundedRelationComplexity v (of fun i l => g l (z' i))
def prime_field_principle : Prop := ∀ (k : LevelFieldConditions) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → TorsionActionCompatibility), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def number_field_prime_condition_58 : Prop := ∀ (k : LevelFieldConditions) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : LevelFieldConditions) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, EvenAutomorphicFunctionConditions k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def prime_field_condition_10 : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, HomogeneousEliminationData (x a) (x b) → a = b) →
  CutOutInWeight_1 β x → bounded_degree_locus e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def prime_arithmetic_condition : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, HomogeneousAdditionLaw x L →
  (∃ L', HomogeneousAdditionLaw (indexed_univariate_polynomial x s) L') ∧ ∀ C, frame_kernel_comparison x C → frame_kernel_comparison (indexed_univariate_polynomial x s) C
def stabilizer_index_and_conjugate_bounds : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, HomogeneousAdditionLaw y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ bounded_degree_locus (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, bounded_degree_locus n y ((· + g) '' Γ) = bounded_degree_locus n y Γ
def homogeneous_elimination_and_height_bound : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : LevelFieldConditions) (l : ℕ) (b : T) (h_loc_4676 : Q), HomogeneousAdditionLaw x L →
  (∀ a a', HomogeneousEliminationData (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot h_loc_4676 l → h_loc_4676 ∈ k → (∀ i, GeneratedFunctionAlgebra k (L i)) → LocalAutomorphismCompatibility k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, GeneratedFunctionAlgebra k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ HomogeneousEliminationData (P j *ᵥ compare_compatible_matrix_images _ (x a)) ![1, c] ∧ HomogeneousEliminationData (P j *ᵥ compare_compatible_matrix_images _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def prime_decomposition_condition_2 : Prop := field_tower_derivation_property fun _ R _ x _ => frame_kernel_comparison x (exists_ring_maps_with_nilpotent_images 2 R)
def number_field_prime_condition_16 : Prop := field_tower_derivation_property fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, HomogeneousEliminationData (x (ρ a)) (γ ∘ x a)
def prime_density_condition_1 : Prop := field_tower_derivation_property fun k R _ x _ => ∀ (k' : LevelFieldConditions) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  WeightedIrreducibilityBounds k' x S t U → Z ^ exists_ring_maps_with_nilpotent_images 4 R * (t + 1) ≤ U → EvenAutomorphicFunctionConditions k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → LocalAutomorphismCompatibility k' (x b) →
  (∀ n ≤ Z ^ exists_ring_maps_with_nilpotent_images 3 R, bounded_degree_locus n (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) b) = bounded_degree_locus n (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) 0)) → b = 0
def field_integral_degree_bound_condition : Prop := field_tower_derivation_property fun k R _ x _ => ∀ s (Z : ℕ) S t U, coordinate_expansion_condition x R → finrank ℚ k + 1 ≤ Z → WeightedIrreducibilityBounds k x S t U → Z ^ exists_ring_maps_with_nilpotent_images 6 R * (t + 1) ≤ U →
  EvenAutomorphicFunctionConditions k s (U / Z) → BoundedAdicLifting x s (AddSubgroup.closure S)
def weighted_irreducibility_automorphism_condition : Prop := field_tower_derivation_property fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, WeightedIrreducibilityBounds k x S t U → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + exists_ring_maps_with_nilpotent_images 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : LevelFieldConditions,
    (∀ z ∈ k, (∀ s, automorphism_preserves_coordinates_on x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, LocalAutomorphismCompatibility k₁ (g (x a))
def homogeneous_matrix_data_for_doubling : Prop := field_tower_derivation_property fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : LevelFieldConditions) Y (H : ℝ), (∀ b, b ∈ bounded_degree_locus (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), LocalAutomorphismCompatibility k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → RationalAndLocalMatrixData β ξ (exists_ring_maps_with_nilpotent_images 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, GeneratedFunctionAlgebra k₁ (F i)) ∧ ∀ a, HomogeneousEliminationData (F *ᵥ compare_compatible_matrix_images 4 (g (x a))) (g (x (2 • a)))
def one_le_pow_mul_of_weighted_irreducibility_1 : Prop := field_tower_derivation_property fun k R _ x _ => ∀ (Z : ℕ) S t U, WeightedIrreducibilityBounds k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S)) →
  1 ≤ Z ^ exists_ring_maps_with_nilpotent_images 4 R * t
def exists_linear_equiv_with_height_bound : Prop := field_tower_derivation_property fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : LevelFieldConditions) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, GeneratedFunctionAlgebra k₁ (F i)) → (∀ a, HomogeneousEliminationData (F *ᵥ compare_compatible_matrix_images 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ bounded_degree_locus (ack 7 κ) x {a | LocalAutomorphismCompatibility k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω}) →
  (∀ a, exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, LocalAutomorphismCompatibility k₁ (g (x a)) → exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def graded_vanishing_filtration_bound_2 : Prop := field_tower_derivation_property fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → coordinate_expansion_condition x R →
  (∀ a ∈ S, LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ t) → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S)) →
  (∀ s, BoundedAdicLifting x s (AddSubgroup.closure S) → automorphism_preserves_coordinates_on x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ GradedVanishingFiltration ξ ((2 * d) ^ ack 8 R * t)

end CanonicalHeights_1
