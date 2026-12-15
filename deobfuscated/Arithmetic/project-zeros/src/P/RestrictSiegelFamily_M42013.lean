module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def restrict_siegel_family (𝔟 : SaturatedSiegelFamilyData M) : Inv_100 R := fun e => Z.red (𝔟.b e)

end GradedCoefficientSystem

end com_125.Field
