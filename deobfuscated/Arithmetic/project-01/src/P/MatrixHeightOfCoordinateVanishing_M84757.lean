import P.WittCoordinateLift_M74378
import P.IsIntegralOfPrimeLocalTests_M55634
set_option autoImplicit false
namespace estimate_le_of_index_le.IntegralSubfield_1
theorem mat_100 : estimate_le_of_index_le.polynomial_degree_condition_11 := fun _ _ _ _ h _ n =>
  haveI := h.1
  exists_quartic_duplication_matrix h.2 fun a => n fun G m => a G m
end estimate_le_of_index_le.IntegralSubfield_1
