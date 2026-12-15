module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.GradedCoefficientSystem
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem map_prime_weight_bound (A : ℝ≥0) (y : M.F) : Z.map_105 (y.prime_weight_bound_of_uniform_estimate A) = (Z.map_105 y).prime_weight_bound_of_uniform_estimate A :=
  Mri_100.transfer_smul_1 _ _ _ A y

theorem map_to_residue_field_smul_2 (t : ℝ≥0) (y : M.F) : Z.map_105 (t • y) = t • Z.map_105 y :=
  Mri_100.filtration_map_smul_1 _ _ _ t y

theorem map_residue_centered (y : M.F) : Z.map_105 y.exists_maximal_ideal_of_valuation = (Z.map_105 y).exists_maximal_ideal_of_valuation := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [(Z.residue_map_preserves_invariants y).1]
  exact Mri_100.filtration_ext_of_dense dense_univ fun a _ => by simp only [map_105, Mri_100.map_filtration_step, Mri_100.shift_step]

end com_125.Field.GradedCoefficientSystem
