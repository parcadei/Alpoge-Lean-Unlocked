module

public import P.ValMono_M81603
import P.ProdMapPermutedRatio_M16301
import P.IntegrableOnPositiveRay_M60512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
def filtration_pairing (x y : Mri_100 L) : ℝ := ∫ p, p.1 * p.2 ∂theta_add_two_smul x y
theorem pairing_sq_eq_integral (x y : Mri_100 L) : filtration_pairing_1 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂theta_add_two_smul x y :=
  ContinuousMeasures.pairing_sq_eq_integral x y
theorem integrable_shifted_step_pairing (x y : Mri_100 L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => Con_101.rel (x.step a) (y.step (a - r)) :=
  ContinuousMeasures.integrable_shifted_step_pairing x y r
theorem chain_eq_of_comparable_steps (x y : Mri_100 L) (r : ℝ) (hr : 0 ≤ r) :
    exists_monic_annihilator_of_commute x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂theta_add_two_smul x y :=
  ContinuousMeasures.chain_eq_of_comparable_steps x y r
theorem integrable_on_positive_ray (x y : Mri_100 L) : IntegrableOn (exists_monic_annihilator_of_commute x y) (Set.Ioi 0) :=
  ContinuousMeasures.integrable_on_positive_ray x y
theorem sum_step_mem {S : Sublattice L} {x y : Mri_100 L} (hx : (Set.range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (pol_100 x y).step c ∈ S :=
  FiniteSumIntegration.sum_step_mem hx hxS hyS c
theorem filtration_sum_comm (x y : Mri_100 L) : pol_100 x y = pol_100 y x :=
  FiniteSumIntegration.filtration_sum_comm x y
theorem filtration_estimate_of_finite_range (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Mri_100 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (pol_100 x y) :=
  FiniteSumIntegration.filtration_estimate_of_finite_range deg S h0 sup hx hy hxS hyS
theorem joint_measure_comp (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x y : Mri_100 L) :
    theta_add_two_smul (comp φ hφ x) (comp ψ hψ y) = (theta_add_two_smul x y).map fun p => (φ p.1, ψ p.2) :=
  FiniteSumIntegration.joint_measure_comp φ ψ hφ hψ x y
theorem joint_measure_self_eq_diagonal (x : Mri_100 L) : theta_add_two_smul x x = x.exists_computable_theta_level.map fun a => (a, a) :=
  FiniteSumIntegration.joint_measure_self_eq_diagonal x
theorem paired_measure_smul (s t : ℝ≥0) (x y : Mri_100 L) :
    theta_add_two_smul (eval_weighted_homogeneous_scale s x) (eval_weighted_homogeneous_scale t y) = (theta_add_two_smul x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  FiniteSumIntegration.paired_measure_smul s t x y
theorem filtration_measure_sum (x y : Mri_100 L) :
    theta_add_two_smul x (pol_100 x y) = (theta_add_two_smul x y).map fun p => (p.1, p.1 + p.2) :=
  FiniteSumIntegration.filtration_measure_sum x y
theorem quadratic_error_bound_3 (x y : Mri_100 L) : (pol_100 x y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 :=
  FiniteSumIntegration.quadratic_error_bound_3 x y
theorem pairing_superadditive (z : Mri_100 L) {x y : Mri_100 L} (hx : (Set.range x.step).Finite)
    (hy : (Set.range y.step).Finite) :
    filtration_pairing z x + filtration_pairing z y ≤ filtration_pairing z (pol_100 x y) :=
  FiniteSumIntegration.ratio_add_le_sum z hx hy
end Mri_100

end Ari_102
