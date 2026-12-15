module
public import P.OnePointFactorNeZero_M36251
public import P.ResiduePairValueEstimate_M17405

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform Filter

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem residue_map_fiber_compatibility {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (s : OnePoint (prime_field_alg_closure P)) (y : M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form ((Z.transcendental_parameter_1 D.exi_107).exi_113 s) (Z.map_105 y) := by
  rw [Z.fiber_eq_residue_pair_value]
  exact Z.residue_pair_value_estimate D (one_point_factor_ne_zero s) y

theorem residue_backward_orbit_specialization {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (y : M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (Z.transcendental_parameter_1 D.exi_107) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit P) (Z.map_105 y)) := by
  haveI : Infinite (OnePoint (prime_field_alg_closure P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (TranscendentalParameter.tendsto_specialized_pairing (Z.transcendental_parameter_1 D.exi_107) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit P) (Z.map_105 y)))
    (Eventually.of_forall fun s => ?_)
  rw [TranscendentalParameter.recover_lattice_coordinate]
  exact Z.residue_map_fiber_compatibility D s y

end GradedCoefficientSystem
end com_125.Field
