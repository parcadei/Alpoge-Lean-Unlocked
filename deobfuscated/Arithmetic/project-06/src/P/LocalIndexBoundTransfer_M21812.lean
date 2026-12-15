import P.ResidueEntropyDistBound_M99098
import P.WittRowMatrix_M01319

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102.number_field_zeta_condition w_arith.AllDegreesForm_1

def local_index_bound_transfer : Prop := prime_measure_square_corner_bounds → exists_teichmuller_expansion_mod_pow → is_prime_residue → residue_entropy_dist_bound →
  independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → ∀ κ₁ l, IndependentSumAdditivity ζ κ κ₁ l → local_index_bounded ξ l

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
