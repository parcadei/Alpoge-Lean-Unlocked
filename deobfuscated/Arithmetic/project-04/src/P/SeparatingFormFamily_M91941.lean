import P.WittCoordinateLift_M44114

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open MvPolynomial IntermediateField DynamicalSetting_1 GT

def PrimeFamilyCompatibility (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def GeometricReductionHypotheses (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def DerivationEmbeddingFamily {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def exists_general_type_subfield_algebraic_over_join : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => GeometricReductionHypotheses Ω R → GeneralType_1 Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), DerivationEmbeddingFamily ι →
    ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def general_type_transitivity : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => GeneralType_1 k Ω → GeneralType_1 Ω R → GeneralType_1 k R
def uniform_rational_point_condition : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → GeneralType_1 k S → GeneralType_1 Ω R

section
variable {N : ℕ}
def CutOutInWeight_1 (δ : ℕ) (X : Set (Fin N → base_field)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) base_field), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def Dominates_1 (δ : ℕ) (X : Set (Fin N → base_field)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra base_field L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) base_field) (b : MvPolynomial (Fin N) base_field)
    (W : IntermediateField base_field L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin base_field (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType_1 base_field W
def poi_100 (K : IntermediateField ℚ base_field) (X : Set (Fin N → base_field)) : Set (Fin N → base_field) := {x ∈ X | ∀ i, x i ∈ K}
end
def Uniformly_1 (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ base_field → Set (Fin N → base_field) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ base_field, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → base_field), CutOutInWeight_1 δ X → p δ B K X

def Uniform_1 : Prop := Uniformly_1 fun δ B K X => Dominates_1 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ poi_100 K X, eval x P = 0
def SeparatingFormFamily : Prop := ∀ μ : ℕ → ℕ, Uniformly_1 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e ≤ B, CutOutInWeight_1 e Z ∧ ¬ Dominates_1 (μ e) Z
def Count_1 : Prop := Uniformly_1 fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra base_field L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType_1 base_field (adjoin base_field (Set.range ξ))) → (poi_100 K X).encard ≤ B
def uniform_hyperelliptic_point_bound : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def CompatibleThresholdExtension : Prop := exists_general_type_subfield_algebraic_over_join ∧ general_type_transitivity ∧ uniform_rational_point_condition
def Quantitative_1 : Prop := CompatibleThresholdExtension ∧ Uniform_1 ∧ SeparatingFormFamily ∧ Count_1 ∧ uniform_hyperelliptic_point_bound

end UniformBounds_1
