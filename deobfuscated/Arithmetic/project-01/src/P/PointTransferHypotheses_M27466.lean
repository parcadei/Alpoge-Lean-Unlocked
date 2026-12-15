import P.GeometricReductionHypotheses_M43846

noncomputable section

open MvPolynomial ProjectiveVarieties_1.ShafarevichVarieties_2 ProjectiveVarieties_1.BirationalCase_1

namespace ProjectiveVarieties_1.IntermediateFieldValuations_4

def polynomial_jet_compatibility (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IntegralProjectiveFamily n d a b I →
    linear_form_gluing_mod_ideal I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → exists_move_with_fiberwise_prime_comap n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def Torsion_1 : Prop := ∀ a, 0 < a → polynomial_jet_compatibility a 0

def intermediate_field_valuation_extension_1 : Prop := ∀ a b, 0 < a → 0 < b → polynomial_jet_compatibility a b

def PointTransferHypotheses {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  FiberwisePrimePresentation n I ∧ (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 I x → GT.GeneralType_1 K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → exists_move_with_fiberwise_prime_comap n O I

def projective_valuation_matrix_condition : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, PointTransferHypotheses n d T I → ∃ J ∈ s, Birational_1 K I J

end ProjectiveVarieties_1.IntermediateFieldValuations_4
