module
public import P.RestrictedFamilyDegreeBound_M84975

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def restrict_model (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData R := SaturatedSiegelFamilyData.gen (Z.restrict_siegel_family 𝔟) (Z.restricted_family_degree_bound 𝔟)

end GradedCoefficientSystem

end com_125.Field
