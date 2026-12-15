module
public import P.IntermediateFieldCondition_M54019

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial

def finite_incidence_condition (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 → p ω.Λ →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.projective_chart_condition_1 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ → ∀ Γ : AddSubgroup (G.FieldValuedPoint E), Γ.FG →
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.BaseChangeCompatibility x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0) →
    derivation_image_spanned_over_base (fun (D : Derivation E K K) a => ω.value_1 a o ξ D) fun _ => True

def fg_subgroup_coordinates_in_finite_extension : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws) (E : Type) [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (Γ : AddSubgroup (G.FieldValuedPoint E)), Γ.FG → ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∀ γ ∈ Γ, ∀ x b, γ.BaseChangeCompatibility x → x b = 1 → ∀ l, x l ∈ F

def finite_index_polynomial_reduction : Prop := ∀ p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop,
  finite_incidence_condition p → intermediate_field_condition_108 → effective_coset_index_condition p

end Corollaries_1.LogCotangent_1
