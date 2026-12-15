import P.LocalIndexBoundTransfer_M21812

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open w_arith.AllDegreesForm_1

theorem modular_transfer_of_reduction (digits : exists_teichmuller_expansion_mod_pow) (valuation_matrix_of_block_normal_form : is_prime_residue) (leaf : residue_entropy_dist_bound)
    (witt_row_matrix_1 : local_index_bound_transfer) (reduce : finite_modular_transfer) : modular_prime_condition_1 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (witt_row_matrix_1 lim digits valuation_matrix_of_block_normal_form leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
