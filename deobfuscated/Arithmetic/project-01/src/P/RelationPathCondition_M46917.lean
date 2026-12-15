import P.ExistsRingMapsWithNilpotentImages_M51845
import P.SpecializesOfNormalizedMonomials_M29904
import P.FieldRangeLeOfRatiosGenerate_M91080
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5
open MvPolynomial Module Matrix E291425 AlgebraicCoordinates_1 AlgebraicCoordinates_1.L AlgebraicCoordinates_1.C ValuedPolynomial_5.BoundedSpecialization
open ValuedPolynomial_5 (coordinate_neighborhood)
noncomputable section

def number_field_extension_condition_24 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : AlgebraicCoordinates_1.DifferentialLieComparison K N s) (X Y : Set (finite_coordinate_space K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → ¬ GeneralPosition_1 (c * s ^ c) X
def bounded_field_extension_condition_1 (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, AlgebraicCoordinates_1.DifferentialLieComparison K N (e j)) (X : ℕ → Set (finite_coordinate_space K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).PrimitiveElementPresentation (X j) (X (j + 1))) → (∀ j ≤ L, wit_100 U (X j)) →
  ∃ EvenAutomorphicFunctionConditions : (K →+* base_field) → (K →+* base_field) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', EvenAutomorphicFunctionConditions σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      number_field_real_constant_1 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', EvenAutomorphicFunctionConditions σ σ' → ∃ γ : Fin (N + 1) → EmbeddingParameters base_field N, embedding_family_condition_1 (W ^ k) γ ∧
      uniform_polynomial_criterion (W ^ k) (X 0) fun x => ∃ a : base_field, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def number_field_extension_condition_73 : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.DifferentialLieComparison K N δ) (σ : K →+* base_field)
  (g : MonomialPhaseOperator N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → LieFactorIsomorphism g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition_1 (c * finrank ℚ K ^ c) (coordinate_neighborhood f ε)
def bounded_field_degree_condition (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ exists_ring_maps_with_nilpotent_images (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : AlgebraicCoordinates_1.DifferentialLieComparison K N s)
  (X Y : Set (finite_coordinate_space K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + number_field_real_constant_1 K) ≤ U → Φ.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y →
    ∃ u : GL (Fin (N + 1)) K, uniform_polynomial_criterion b X fun x => ht (u.1.mulVec x) ≤ η * U
def integral_theta_condition : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ exists_ring_maps_with_nilpotent_images (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.DifferentialLieComparison K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition_1 (c * finrank ℚ K ^ κ) (coordinate_neighborhood f ε)
def uniform_height_control_along_paths : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : ProjectiveKobayashiChain K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, wit_100 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def intermediate_field_height_condition_16 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition_1 D {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x} → (∀ P ∈ S, f.EquivariantAnalyticProjection P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : ProjectiveKobayashiChain K q n T, ∀ ν ≤ T, wit_100 H₀ (C.Y ν)
def intermediate_field_degree_condition_14 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (D : ℕ) (x : finite_coordinate_space K 2),
  x ≠ 0 → ¬ f.FermionicVacuumRelations x → ¬ GeneralPosition_1 D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticAction_1^[j] x} → Nonempty (FiniteCoordinateOrbit f δ0 D (c * D ^ c) x)
def number_field_embedding_hypothesis : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (mem_succ_of_bounded_iteration : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, AlgebraicCoordinates_1.DifferentialLieComparison K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, mem_succ_of_bounded_iteration^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (mem_succ_of_bounded_iteration s) = δ * m s) →
  (∀ s, GeneralPosition_1 (c * finrank ℚ K ^ κ) (approximate_orbit_set (specializes_of_normalized_monomials mem_succ_of_bounded_iteration ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def relation_path_condition : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (D a : ℕ)
  (x : finite_coordinate_space K 2) (ε : ℝ) (Z : FiniteCoordinateOrbit f δ0 D a x), ¬ f.FermionicVacuumRelations x → x ∈ coordinate_neighborhood f.derivation_compatibility_of_realizations ε → (∀ s, ¬ analytic_function_subring (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def intermediate_field_height_condition_14 : Prop := ∃ c ≤ exists_ring_maps_with_nilpotent_images (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (P : WittCoordinateLift (padic_matrix_set_transform K) 2)
  (O : Place_1 (padic_matrix_set_transform K) P.Φ) (z : P.Φ) (x : finite_coordinate_space K 2) (ε : ℝ), Over (disjoint_average_norm_dist_bounds f δ0) P P → HasBoundedRelationComplexity P → analytic_function_subring P → bou_100 P O → WeightedAutomorphyFactor P O z →
    O.valuation_tuple_compatibility P.y (up x) → ¬ f.FermionicVacuumRelations x → x ∈ coordinate_neighborhood f.derivation_compatibility_of_realizations ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def number_field_descent_condition_7 : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (σ : K →+* base_field)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition_1 D {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x} → (∀ P ∈ S, f.FermionicVacuumRelations P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : ProjectiveKobayashiChain K (δ ^ 2) n T, ∀ ν ≤ T, wit_100 H₀ (C.Y ν)) ∨ Nonempty (DifferentialEliminationSequence f σ b D n J)
def number_field_extension_condition_69 : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* base_field) (m : ℕ) (C : HomogeneousEliminationData σ m) (X : Set (finite_coordinate_space K 1))
  (g : GL (Fin 3) base_field) (U : ℝ), 1 ≤ U → GeneralPosition_1 (c * m ^ c) X → (∀ t ∈ X, ValuedFieldExtensions_6.affineHeight_1 (g.1 *ᵥ C.field_range_le_of_ratios_generate (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def subfield_generation_hypothesis : Prop := number_field_extension_condition_24 → (∀ N, bounded_field_extension_condition_1 N) → number_field_extension_condition_73 → (∀ N, 1 ≤ N → bounded_field_degree_condition N) → integral_theta_condition
def intermediate_field_basis_condition : Prop := integral_theta_condition → erdos_szemeredi_conjecture ∧ erdos_szemeredi_condition_2
def number_field_descent_condition_8 : Prop := number_field_extension_condition_24 → bounded_field_extension_condition_1 1 → uniform_height_control_along_paths
def subfield_specialization_hypothesis : Prop := integral_theta_condition → uniform_height_control_along_paths → projective_endomorphism_lower_bound
def relative_field_bound_1 : Prop := integral_theta_condition → intermediate_field_height_condition_16 → uniform_height_control_along_paths → sum_product_growth_condition
def field_tower_condition_8 : Prop := integral_theta_condition → number_field_descent_condition_7 → uniform_height_control_along_paths → Uniform_1

end
end ArithmeticPolynomials_5
