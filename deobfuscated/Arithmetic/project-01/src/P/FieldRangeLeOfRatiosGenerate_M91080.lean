import P.ArithmeticAction_M12807
import P.NumberFieldExtensionCondition_M17326
import P.ErdosSzemerediConjecture_M99711
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1
open MvPolynomial Module E291425 Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def ProjectiveEndomorphismData.up (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (y : finite_coordinate_space base_field 2) : finite_coordinate_space base_field 2 := fun i => eval₂ σ y (f.F i)
def embedded_point_condition (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (b : ℕ) (x : finite_coordinate_space base_field 2) : Prop :=
  ¬ GeneralPosition_1 b {y : finite_coordinate_space base_field 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : base_field), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (g : GL (Fin 3) base_field) (U : ℝ) : Prop := ∀ y : finite_coordinate_space base_field 2,
  (∃ (m n : ℕ) (c : base_field), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → ValuedFieldExtensions_6.affineHeight_1 (g.1 *ᵥ y) ≤ U
structure HomogeneousEliminationData (σ : K →+* base_field) (m : ℕ) where
  ι : Fin 3 → EmbeddingParameters K 1
  q : EmbeddingParameters K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  eq_zero_of_residue_pairings : ∀ t : finite_coordinate_space base_field 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def HomogeneousEliminationData.field_range_le_of_ratios_generate {σ : K →+* base_field} {m : ℕ} (C : HomogeneousEliminationData σ m) (t : finite_coordinate_space base_field 1) : finite_coordinate_space base_field 2 := fun i => eval₂ σ t (C.ι i)
structure DifferentialEliminationSequence (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, HomogeneousEliminationData σ (m j)
  φ : ∀ j, DifferentialLieComparison K 1 (e j)
  X : ℕ → Set (finite_coordinate_space K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).PrimitiveElementPresentation (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, GeneralPosition_1 n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.FermionicVacuumRelations fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → embedded_point_condition f σ b ((C j).field_range_le_of_ratios_generate t) → embedded_point_condition f σ b ((C j).field_range_le_of_ratios_generate t') → ∃ c : base_field, t' = c • t

def projective_chains_or_elimination_sequence : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition_1 D {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x} → (∀ P ∈ S, f.FermionicVacuumRelations P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : ProjectiveKobayashiChain K q n T, ∀ ν ≤ T, wit_100 H₀ (C.Y ν)) ∨ Nonempty (DifferentialEliminationSequence f σ b D n J)
def arithmetic_polynomial_bound_46 : Prop := ArithmeticPolynomial_2.binary_map_point_card_bound → projective_chains_or_elimination_sequence
def smooth_action_condition_1 : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* base_field) (m : ℕ) (C : HomogeneousEliminationData σ m) (X : Set (finite_coordinate_space K 1))
  (g : GL (Fin 3) base_field) (U : ℝ), 1 ≤ U → GeneralPosition_1 (c * m ^ c) X → (∀ t ∈ X, ValuedFieldExtensions_6.affineHeight_1 (g.1 *ᵥ C.field_range_le_of_ratios_generate (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def differentiable_family_condition_3 : Prop := number_field_extension_condition_16 → smooth_action_condition_1
def rationality_condition : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (D J : ℕ)
  (C : DifferentialEliminationSequence f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) base_field) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, wit_100 τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def number_field_polynomial_condition_85 : Prop := number_field_extension_condition_16 → ArithmeticPolynomial_2.binary_map_point_card_bound → rationality_condition
def number_field_elimination_condition_2 : Prop := FiberDegreeBounds → projective_chains_or_elimination_sequence → smooth_action_condition_1 → intermediate_field_height_condition_1 → rationality_condition → erdos_szemeredi_conjecture_1

end
end AlgebraicCoordinates_1
