module
public import P.ModifyIdeal_M58571
public import P.LogParameterIntegrality_M95130

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1 Polynomial

def prime_polynomial_condition_38 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (modify_ideal S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def prime_product_bound : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → naturalRadical_1 k * modify_ideal S k ≤ (∏ p ∈ S with p.Prime, p) * k

def prime_residue_hypothesis_2 : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def prime_polynomial_condition_30 : Prop := prime_product_bound → prime_residue_hypothesis_2 → separable_polynomial_radical_lower_bound_1 → prime_polynomial_condition_38

end w_arith.FiniteIndexFilters
