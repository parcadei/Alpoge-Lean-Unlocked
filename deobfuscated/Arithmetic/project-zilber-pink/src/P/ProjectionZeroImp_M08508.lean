module

public import P.LocalDefectBound_M63302
public import P.SatisfiesMaskedBounds_M82434
public import P.BoundedParameterSetOfLoc_M68071
public import P.ExistsDisjointRenaming_M12358

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {Γ Δ : Type}

theorem masked_prime_estimate (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Indep Z Z')
    {p : configuration_space prime_measure_index} (hp : p.EventualResidueModel) (hu : bou_100 Z (A.F p)) {x : A.M.F} (hx : bou_100 Z' x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    local_derivation_defect (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).mul_volume_ball_le_lintegral_of_circle_average = 0 := (A.toNormalizedMeasureAction.eventual_residue_invariants hp).1
  have hip : matrix_family_bilinear_form (A.F p) x = 0 := bilinear_form_eq_zero_of_indep int_109 (mem_polar_cone_of_eventual_residue_model hp) hu hx
  have hnn := local_derivation_defect_nonneg (A.pl ℓ) hu0 hx0
  have hb := bounded_parameter_of_zero_component hI ℓ int_109 hp hu hx hx0
  unfold local_derivation_defect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem projection_zero_imp (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Indep Z Z')
    {p : configuration_space prime_measure_index} (hp : p.EventualResidueModel) (hu : bou_100 Z (A.F p)) {x : A.M.F} (hx : bou_100 Z' x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    {y : A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (x ⊞₂ A.F p)) := by
  have hd := masked_prime_estimate hI ℓ int_109 hp hu hx hx0
  have h := local_defect_bound (A.pl ℓ) hy hx0 (A.toNormalizedMeasureAction.eventual_residue_invariants hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end com_125
