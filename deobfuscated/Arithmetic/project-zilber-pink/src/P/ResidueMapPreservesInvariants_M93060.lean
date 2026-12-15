module
public import P.ExistsAlgClosedValuationExtension_M10891
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.PairingLeAndNormEq_M20991

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace com_125.Field.GradedCoefficientSystem
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

@[simp] theorem map_to_residue_field_step (y : M.F) (a : ℝ) : (Z.map_105 y).step a = Z.red (y.step a) :=
  Mri_100.map_filtration_step _ _ _ y a

theorem residue_map_preserves_invariants (y : M.F) : (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (Z.map_105 y) = isi_100 y := by
  have hn : isi_100 (Z.map_105 y) = isi_100 y :=
    (Mri_100.pairing_le_and_norm_eq (Z.red (κ := Unit)) (fun S => Z.eventually_exists_bounded_ratio_multiplier_1 S) Z.red_top y y).2
  refine ⟨?_, hn⟩
  have hip : matrix_family_bilinear_form (Z.map_105 y) (Z.map_105 y) ≤ matrix_family_bilinear_form y y := by
    unfold matrix_family_bilinear_form
    rw [dist_self, dist_self, hn]
  have hl : Mri_100.theta_add_two_smul (Z.map_105 y) (Z.map_105 y) = Mri_100.theta_add_two_smul y y :=
    Mri_100.IntegrableFunctions_2.transfer_map_add (Z.red (κ := Unit)) (fun S => Z.eventually_exists_bounded_ratio_multiplier_1 S) Z.red_top hip
  simp only [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, Mri_100.exists_computable_theta_level, hl]

theorem pairing_le_residue_pairing (x y : M.F) : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (Z.map_105 x) (Z.map_105 y) :=
  (Mri_100.pairing_le_and_norm_eq (Z.red (κ := Unit)) (fun S => Z.eventually_exists_bounded_ratio_multiplier_1 S) Z.red_top x y).1

theorem dist_residue_map_le_1 (y y' : M.F) : dist (Z.map_105 y) (Z.map_105 y') ≤ dist y y' := by
  have h := (Mri_100.lipschitz_with_one_pullback (Z.red (κ := Unit)) (fun S => Z.eventually_exists_bounded_ratio_multiplier_1 S) Z.red_top).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end com_125.Field.GradedCoefficientSystem
