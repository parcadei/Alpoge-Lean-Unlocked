import P.AbelianVariety_M83666
import P.ComputableNatMul_M19748

namespace NumberFieldEmbeddings_1

open Matrix

def four_block_equiv_1 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def fourfold_period_matrix {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (four_block_equiv_1 h) (four_block_equiv_1 h)

end NumberFieldEmbeddings_1
