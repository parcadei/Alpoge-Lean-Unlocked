import P.SubgroupBoundCondition_M04503

namespace NumberFieldEmbeddings_1

open Matrix

variable {g h : ℕ}

def period_matrix_relation_1 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * period_matrix_1 Ω = period_matrix_1 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def number_field_matrix_condition_53 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → period_subgroup_matrix_condition Λ W → FlatGradedFrame (period_matrix_1 W) j →
  integral_matrix_compatibility_1 j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ComplexArithmetic.K.Adj_101 Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ (∀ z ∈ period_subgroup_locus Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      period_matrix_relation_1 Ω W (H t).factorial

def period_matrix_arithmetic_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : Eff_100.Equ_100) [NumberField L]
  (z : AlgebraicPeriodData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → ComplexArithmetic.K.Adj_101 W →
  period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → period_matrix_height_condition (H n) z.Ω

end NumberFieldEmbeddings_1
