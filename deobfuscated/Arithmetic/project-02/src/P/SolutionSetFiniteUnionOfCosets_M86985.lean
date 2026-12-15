import P.FieldValuedPoint_M38506

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField

def solution_set_finite_union_of_cosets : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.FieldValuedPoint (algebraMap K Algebraic_1) × Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace SemiAbelianExtension

def solution_set_finite_union_of_cosets : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.FieldValuedPoint, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.FieldValuedPoint × Subgroup G.FieldValuedPoint), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def weierstrass_relation_1 : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.FieldValuedPoint × Subgroup G.FieldValuedPoint),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end SemiAbelianExtension
end AbelianSetting_1
