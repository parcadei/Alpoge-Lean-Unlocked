module
public import P.MatrixFourierTransform_M19468

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def valuation_transfer_product (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def residue_index_3 (i : ℕ) : ℕ := i / 3 + 1

def matrix_residue_condition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (residue_index_3 i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ zmod_two_by_two_matrix_pairing X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def modular_matrix_relation (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (matrix_residue_condition ψ i), Finsupp.single (residue_index_3 i, X) 1

noncomputable def combined_sequence_term (h_mem_248 h_loc_8077 : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else h_mem_248 (residue_index_3 i)) + (if i % 3 = 0 then 0 else h_loc_8077 (residue_index_3 i))

open Classical in
noncomputable def residue_matrix_coefficients (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ zmod_two_by_two_matrix_pairing X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def matrix_weight_vector (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  residue_matrix_coefficients q ψ + ∑ i ∈ Finset.range n, w' i • modular_matrix_relation ψ i

end Corollaries_1
