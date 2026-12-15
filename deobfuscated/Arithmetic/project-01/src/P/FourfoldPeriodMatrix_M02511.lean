import P.FlatGradedFrame_M65233

namespace NumberFieldEmbeddings_1

open Matrix

def four_block_equiv_1 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def fourfold_period_matrix {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (four_block_equiv_1 h) (four_block_equiv_1 h)

def computable_matrix_condition_1 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, abelian_model_condition n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, period_subgroup_matrix_condition Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    abelian_model_condition (H n) P → ∃ Λ', P Λ' ∧ lattice_relation Λ' (period_subgroup_locus (fourfold_period_matrix Ω))

end NumberFieldEmbeddings_1
