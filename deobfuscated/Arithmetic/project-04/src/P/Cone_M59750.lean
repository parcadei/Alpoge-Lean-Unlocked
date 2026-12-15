import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Algebra.Rat
set_option autoImplicit false

namespace PolynomialExtensions_1

def con_100 {ι : Type} (n₀ : ι → ℕ) (V : Finset (ι → ℕ)) : Set (ι → ℕ) :=
  {n | ∃ m : (ι → ℕ) → ℕ, ∀ i, n i = n₀ i + ∑ v ∈ V, m v * v i}

def generated_transform_condition {ι : Type} (S : Set (ι → ℕ)) : Prop :=
  ∃ T : Finset ((ι → ℕ) × Finset (ι → ℕ)),
    (∀ p ∈ T, ∀ v ∈ p.2, ∀ v' ∈ p.2, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ S = ⋃ p ∈ T, con_100 p.1 p.2

def polynomial_field_condition_2 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  generated_transform_condition {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def polynomial_map_family_condition : Prop := polynomial_field_condition_2 (AlgebraicClosure ℚ)

end PolynomialExtensions_1
