import P.FlatGradedFrame_M65233

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField CategoryTheory

def Isomorphic_1 {K : Equ_100} (A B : Abe_100 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def uniform_field_bound (g d n N : ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] (A : Fin (N + 1) → Abe_100 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound (A i) w) → ∃ a b, a ≠ b ∧ Isomorphic_1 (A a) (A b)

def number_field_extension_condition_35 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, uniform_field_bound g n n (B n)

def number_field_generator_condition_4 : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, uniform_field_bound g d n (B n)

end NumberFieldEmbeddings_1
