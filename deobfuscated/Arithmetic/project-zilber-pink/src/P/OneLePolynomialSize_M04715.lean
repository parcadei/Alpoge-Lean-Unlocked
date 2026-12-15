module
public import P.UltrafilterGaloisBounds_M67883
public import P.ExistsEvalEncoding_M47615

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisFields
open com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_polynomial_size (p : PadicComplexValuation L) : 1 ≤ polynomial_size_2 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (prime_ideal_residue_card (RingHom.ker p.1.ι) (prime_mem_ker p.1.ι)).1

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisFields
