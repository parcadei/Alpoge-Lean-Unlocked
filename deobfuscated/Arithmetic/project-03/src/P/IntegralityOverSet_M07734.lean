module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57

open NumberField Module

def integrality_over_set {K : Type} [Field K] (B O : Set K) : Prop :=
  ∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹

def exists_order_differential_generators : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K), finrank K Ω[K⁄L] = g → order_subalgebra_condition L B →
    ∃ t : Fin g → K, (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧
      KaehlerDifferential.D L K b = ∑ i, c i • KaehlerDifferential.D L K (t i)

def ess_finite_type_and_smooth_of_integrality : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B O : Subalgebra (𝓞 L) K), order_subalgebra_condition L B → B ≤ O → integrality_over_set (B : Set K) O →
    Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def has_integral_generator : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B : Subalgebra (𝓞 L) K), order_subalgebra_condition L B → IsNoetherianRing B ∧ IsIntegrallyClosed B

def exists_valuation_overring_excluding_element_1 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B →
  IsIntegrallyClosed B → IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    integrality_over_set (B : Set K) O ∧ x ∉ O

end w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57
