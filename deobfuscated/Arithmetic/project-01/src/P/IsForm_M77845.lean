import P.FlatGradedFrame_M65233

namespace NumberFieldEmbeddings_1

open Matrix NumberField Eff_100

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def fourfold_period_matrix_1 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => period_matrix_1 Ω).submatrix finProdFinEquiv.symm id

def IsForm_1 (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := ComplexArithmetic.K.Adj_101 W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ period_subgroup_locus W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def arithmetic_matrix_condition_14 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → abelian_model_condition n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, period_subgroup_matrix_condition Λ Ω ∧ ∀ W, IsForm_1 (fourfold_period_matrix_1 Ω) W →
    ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end NumberFieldEmbeddings_1
