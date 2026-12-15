import P.PrimitiveElementPresentation_M64117
import P.RankLevelSizeBounds_M13941

set_option autoImplicit false
namespace UniformPoints_1.GeneralPosition_1
open MvPolynomial IntermediateField DynamicalSetting_1 GT E291425 Set NumberField Module Height
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)
open root_coordinate_subspace (prime_matrix_condition_of_siegel_geometry)

def Bounded_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds_1.GeometricReductionHypotheses k K → GeneralType_1 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular_1 D m g ∧ Regular_1 D m g' ∧ a = g / g'} = ⊤
def intermediate_field_count_bound : Prop := uniform_field_extension_predicate_bound fun _ B k L _ _ _ => {W : IntermediateField k L | GeneralType_1 k W}.encard ≤ B
def PrimitiveElementPresentation : Prop := uniform_field_extension_predicate_bound fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType_1 k W → ENat.card (W →ₐ[k] L) ≤ B
def Uniform_1 : Prop := Uniformly_1 fun _ B K X => (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e X) → complex_realization_condition B K X
def Lang_1 : Prop := Uniformly_1 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 B Z ∧ ∀ e, ¬ UniformBounds_1.GeneralPosition_1.Dominates_1 e Z
def Count_1 : Prop := Uniformly_1 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType_1 k (adjoin k (range ξ))) → (poi_100 K X).encard ≤ B
def Hyperbolic_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → CutOutInWeight_1 σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType_1 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, finrank_adjoin_le_card_of_galois_labels k (y i) ≤ G σ * (prime_matrix_condition_of_siegel_geometry k E - 1)
def uniform_polynomial_criterion (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → GeneralType_1 k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def number_field_subfield_condition : Prop := uniform_polynomial_criterion fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [IsCurveFunctionField k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, finrank_adjoin_le_card_of_galois_labels k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, finrank_adjoin_le_card_of_galois_labels k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, finrank_adjoin_le_card_of_galois_labels k (y i) ≤ B * (H + prime_matrix_condition_of_siegel_geometry k E)
def RankLevelSizeBounds : Prop := uniform_polynomial_criterion fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def CompatibleThresholdExtension : Prop := Bounded_1 ∧ intermediate_field_count_bound ∧ PrimitiveElementPresentation
def FieldPointFunctor : Prop := Uniform_1 ∧ Lang_1 ∧ Count_1
def number_field_zeta_condition : Prop := Hyperbolic_1 ∧ number_field_subfield_condition ∧ RankLevelSizeBounds
end UniformPoints_1.GeneralPosition_1
