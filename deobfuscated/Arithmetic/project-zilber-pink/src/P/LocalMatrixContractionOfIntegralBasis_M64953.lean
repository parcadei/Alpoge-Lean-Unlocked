import P.LocalSubspaceMap_M64991
import P.IntegralBasisLocalResidueBound_M73833

namespace w_arith.AllDegreesForm_1

theorem local_matrix_contraction_of_integral_basis : valuation_patch_integral_extension_condition := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.local_integral_basis_consequence ℓ t X Y, fun ℓ _ _ _ t t' S n h_loc_16547 hn => h.integral_basis_local_prime_bound ℓ t t' S n h_loc_16547 hn,
    fun ℓ y hy => h.integral_basis_local_residue_bound ℓ y hy⟩

end w_arith.AllDegreesForm_1
