import P.ArithmeticAction_M26659
import P.ExistsSectionDerivativeMatrix_M43400
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1
open MvPolynomial Module E291425
noncomputable section

abbrev finite_coordinate_space (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev EmbeddingParameters (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure DifferentialLieComparison (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → EmbeddingParameters K N
  hom : ∀ i, (F i).IsHomogeneous e
  eq_zero_of_residue_pairings : ∀ x : finite_coordinate_space (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def DifferentialLieComparison.arithmeticAction_1 (f : DifferentialLieComparison K N e) (x : finite_coordinate_space K N) : finite_coordinate_space K N := fun i => eval x (f.F i)
def ProjectiveEndomorphismData.derivation_compatibility_of_realizations {δ : ℕ} (f : ProjectiveEndomorphismData K δ) : DifferentialLieComparison K 2 δ := ⟨f.F, f.hom, f.eq_zero_of_residue_pairings⟩
def DifferentialLieComparison.PrimitiveElementPresentation (f : DifferentialLieComparison K N e) (X Y : Set (finite_coordinate_space K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.arithmeticAction_1 x ∈ Y
def uniform_polynomial_criterion (k : ℕ) (X : Set (finite_coordinate_space K N)) (p : finite_coordinate_space K N → Prop) : Prop :=
  ∃ (G : EmbeddingParameters K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def GeneralPosition_1 (k : ℕ) (X : Set (finite_coordinate_space K N)) : Prop := ¬ uniform_polynomial_criterion k X fun _ => False
def ht [NumberField K] (x : finite_coordinate_space K N) : ℝ := Height.logHeight x / finrank ℚ K
def wit_100 [NumberField K] (U : ℝ) (X : Set (finite_coordinate_space K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def embedding_family_condition_1 (k : ℕ) (γ : Fin (N + 1) → EmbeddingParameters K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → EmbeddingParameters K N) (M : EmbeddingParameters K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def ParameterIdentities (γ : Fin (N + 1) → EmbeddingParameters K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : EmbeddingParameters K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def number_field_real_constant_1 (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def general_position_obstruction : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : DifferentialLieComparison K N s) (X Y : Set (finite_coordinate_space K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → ¬ GeneralPosition_1 (c * s ^ c) X
def intermediate_field_boundedness (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, DifferentialLieComparison K N (e j)) (X : ℕ → Set (finite_coordinate_space K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).PrimitiveElementPresentation (X j) (X (j + 1))) → (∀ j ≤ L, wit_100 U (X j)) →
  ∃ EvenAutomorphicFunctionConditions : (K →+* base_field) → (K →+* base_field) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', EvenAutomorphicFunctionConditions σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      number_field_real_constant_1 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', EvenAutomorphicFunctionConditions σ σ' → ∃ γ : Fin (N + 1) → EmbeddingParameters base_field N, embedding_family_condition_1 (W ^ k) γ ∧
      uniform_polynomial_criterion (W ^ k) (X 0) fun x => ∃ a : base_field, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def intermediate_field_degree_condition_29 : Prop := ∀ (k : ℕ) (γ : Fin 2 → EmbeddingParameters base_field 1), embedding_family_condition_1 k γ → ParameterIdentities γ
def intermediate_field_elimination_condition_1 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ),
  ¬ GeneralPosition_1 (c * finrank ℚ K ^ κ) {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x} ∨ ∀ (σ σ' : K →+* base_field) (k : ℕ) (γ : Fin 3 → EmbeddingParameters base_field 2), embedding_family_condition_1 k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → ParameterIdentities γ
def eventual_linear_change_height_criterion : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : DifferentialLieComparison K 2 s)
  (X Y : Set (finite_coordinate_space K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + number_field_real_constant_1 K) ≤ U → Φ.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y →
    ∃ u : GL (Fin 3) K, uniform_polynomial_criterion b X fun x => ht (u.1.mulVec x) ≤ η * U
structure ProjectiveKobayashiChain (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, DifferentialLieComparison K 1 (e ν)
  Y : ℕ → Set (finite_coordinate_space K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).PrimitiveElementPresentation (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, GeneralPosition_1 n (Y ν)
def intermediate_field_height_condition_1 : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : ProjectiveKobayashiChain K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, wit_100 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def exists_bounded_projective_kobayashi_chains : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition_1 D {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x} → (∀ P ∈ S, f.EquivariantAnalyticProjection P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : ProjectiveKobayashiChain K q n T, ∀ ν ≤ T, wit_100 H₀ (C.Y ν)

def number_field_extension_condition_123 : Prop := general_position_obstruction → intermediate_field_boundedness 2 → intermediate_field_elimination_condition_1 → eventual_linear_change_height_criterion → FiberDegreeBounds
def number_field_adjoin_condition_1 : Prop := FiberDegreeBounds → exists_bounded_projective_kobayashi_chains → intermediate_field_height_condition_1 → sum_product_growth_condition

end
end AlgebraicCoordinates_1
