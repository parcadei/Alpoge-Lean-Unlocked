module

public import P.ResidueFieldSpecialization_M48605
import P.DistLeOfRareResidueError_M50916
import P.ValuationPowDegreeLeOfTotalDegreeLe_M02538

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem Full_1.Local_1.paired_bound_of_eight_dvd {Z : Full_1} (P : Nat.Primes) (D : Z.Local_1 P) :
    Nonempty (ResidueFieldSpecialization Z.rational_measure_action D.prime_measure_data_1 (prime_field_alg_closure P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.residue_field_specialization_mod_prime.elim fun r => r.formally_etale_derivation_extension (K' := AlgebraicClosure (ZMod P.1))

end Ari_102
