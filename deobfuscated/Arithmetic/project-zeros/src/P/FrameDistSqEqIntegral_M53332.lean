module

public import P.IntegrableOnPositiveRay_M80258
import P.EqZeroOfGridVanishing_M11502
import P.TendstoValOfErrorTendstoZero_M02727

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
theorem filtration_pairing_self (x : Mri_100 L) : filtration_pairing_1 x x = 0 := ContinuousMeasures.filtration_pairing_self x
theorem filtration_pairing_comm (x y : Mri_100 L) : filtration_pairing_1 x y = filtration_pairing_1 y x := by
  simp only [filtration_pairing_1, add_comm]
theorem filtration_pairing_triangle (x y z : Mri_100 L) : filtration_pairing_1 x z ≤ filtration_pairing_1 x y + filtration_pairing_1 y z :=
  ContinuousMeasures.filtration_pairing_triangle x y z
theorem eq_of_filtration_pairing_zero {x y : Mri_100 L} (h : filtration_pairing_1 x y = 0) : x = y := ContinuousMeasures.eq_of_filtration_pairing_zero h
instance : MetricSpace (Mri_100 L) where
  dist := filtration_pairing_1
  dist_self := filtration_pairing_self
  dist_comm := filtration_pairing_comm
  dist_triangle := filtration_pairing_triangle
  eq_of_dist_eq_zero := eq_of_filtration_pairing_zero
theorem dist_eq_sqrt_integral (x y : Mri_100 L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r)) := rfl
theorem frame_dist_sq_eq_integral (x y : Mri_100 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂theta_add_two_smul x y := pairing_sq_eq_integral x y
theorem integrable_step_distance_bound (x y : Mri_100 L) : Integrable (fun a => Con_101.is_term_conditional_prod (x.step a) (y.step a)) ∧
    ∫ a, Con_101.is_term_conditional_prod (x.step a) (y.step a) ≤ √(paired_integrals_eq_diagonal L) * dist x y :=
  ⟨ContinuousMeasures.integrable_step_product x y, ContinuousMeasures.integrable_step_distance_bound x y⟩
theorem exists_finite_step_approximation_1 (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Mri_100 L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  ContinuousMeasures.exists_finite_step_approximation_1 x hε
theorem dense_finite_range_filtrations : Dense {x : Mri_100 L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := exists_finite_step_approximation_1 x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem exists_field_model_of_saturation : CompleteSpace (Mri_100 L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := ContinuousMeasures.pairing_tendsto_zero u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem exists_subsequence_step_tendsto_zero {x : ℕ → Mri_100 L} {y : Mri_100 L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => Con_101.is_term_conditional_prod ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  ContinuousMeasures.exists_subsequence_step_tendsto_zero (tendsto_iff_dist_tendsto_zero.1 h)
end Mri_100

end Ari_102
