module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M48227
public import P.PolynomialExpressionBoundMapOfMonomial_M76271
public import P.StepValLeShiftAddDist_M26886
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem theta_level_eq_1 (c : FixedPairDecomposition M) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.residue_pair_value_2 c p).exists_computable_theta_level = (c.exi_113 p').exists_computable_theta_level := by
  refine Mri_100.step_val_limit_equality (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.restrict_fixed_pair c).binary_row_image_bound p).adjoint_sub_eq_smul_imaginary_unit.step a) = val ((c.binary_row_image_bound p').adjoint_sub_eq_smul_imaginary_unit.step a)
  rw [IsCompleteFiltration.step_eq_1, IsCompleteFiltration.step_eq_1, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, SaturatedSiegelFamilyData.fiber_rank_eq _ hp']
  exact (Z.model_transform_bounds (c.deg a)).2.1

end GradedCoefficientSystem

end com_125.Field
