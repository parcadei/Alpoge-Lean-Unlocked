import P.PrimeNotMemKerSq_M42486
import P.PrimeMemResidueSpecializationKer_M45627

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

theorem number_field_prime_condition_holds_3 : residue_error_number_field_prime_condition := fun _ _ _ P =>
  ⟨fun τ => prime_not_mem_ker_sq P τ, fun τ τ' h => witt_hom_ext_zero_coeff P τ τ' h⟩

end w_arith.AllDegreesForm_1
