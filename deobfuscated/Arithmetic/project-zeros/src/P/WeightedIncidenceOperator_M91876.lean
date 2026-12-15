module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

def weighted_incidence_operator {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

def model_level_integral (𝔟 : SaturatedSiegelFamilyData M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1)))
    (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic E (B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1))))).toReal

end PrimeIdealModel
end com_125.Field
