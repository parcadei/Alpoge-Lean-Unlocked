import P.InvariantSiegelFamily_M72022
set_option autoImplicit false

namespace ValuedFieldExtensions_3.coordinate_valuation_1
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section

theorem exists_nsmul_mem_lattice_span : paired_representation_bounds_empty := fun σ _ c h =>
  (σ.exists_rational_shift_diagonal (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end ValuedFieldExtensions_3.coordinate_valuation_1
