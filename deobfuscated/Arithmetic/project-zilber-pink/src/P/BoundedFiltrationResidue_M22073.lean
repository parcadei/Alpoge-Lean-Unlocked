module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundAfterSpecialization_M96062

@[expose] public section

noncomputable section
namespace com_125.Field.GradedCoefficientSystem
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem bounded_filtration_residue {z : M.F} {R' : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z R') : weighted_atlas_transform.is_bounded_integral_filtration (Z.map_105 z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [map_to_residue_field_step, map_to_residue_field_step, h1 a]
  · rw [map_to_residue_field_step, h2]
    exact reduction_top_1 Z
  · rw [map_to_residue_field_step, h3]
    exact reduction_bot Z

theorem basis_reduction_commutes (z : M.F) (R' : ℕ) : weighted_atlas_transform.exists_common_integral_basis (Z.map_105 z) R' = Z.red (weighted_atlas_transform.exists_common_integral_basis z R') := by
  unfold weighted_atlas_transform.exists_common_integral_basis
  rw [derivative_sum_reduction]
  simp only [map_to_residue_field_step]

end com_125.Field.GradedCoefficientSystem
