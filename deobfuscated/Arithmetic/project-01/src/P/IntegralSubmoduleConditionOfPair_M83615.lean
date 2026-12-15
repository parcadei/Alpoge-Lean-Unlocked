module
public import Mathlib

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

def integral_submodule_condition_4 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (S : Subalgebra k A),
    (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
    ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

def integral_submodule_condition_3 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) → (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A

def integral_submodule_condition_2 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) →
    (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A ∧ ∀ S : Subalgebra k A,
      (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
        ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

theorem integral_submodule_condition_of_pair (h₁ : integral_submodule_condition_4)
    (h₂ : integral_submodule_condition_3) : integral_submodule_condition_2 := by
  intro k A _ _ _ _ _ 𝒜 _ hu h1
  exact ⟨h₂ k A 𝒜 hu h1, fun S hS => h₁ k A 𝒜 S hS⟩

end w_arith.AbelianHeights_1.dedekind_fiber
