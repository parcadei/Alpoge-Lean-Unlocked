module
public import P.FinsetSumMemCone_M52545
public import P.DistResidueMapLe_M30227
import P.BoxConeOfObservable_M48550

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (A : DenseRationalPlaceSystem) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}

theorem joint_centered_observable_bound (hX : joint_observable_condition h_loc_24608) (a b f : κ → A.M.F)
    (ha : ∀ k, bou_100 (h_loc_24608 k) (a k) ∧ (a k).mul_volume_ball_le_lintegral_of_circle_average = 0) (hb : ∀ k, bou_100 (h_loc_24608 k) (b k) ∧ (b k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hf : ∀ k, bou_100 (h_loc_24608 k) (f k) ∧ (f k).mul_volume_ball_le_lintegral_of_circle_average = 0) (r : ℝ≥0) :
    (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ r • prime_power_fiber_scaling_finset_sum Finset.univ f) ⊞₂ (prime_power_fiber_scaling_finset_sum Finset.univ b ⊞₂ r • prime_power_fiber_scaling_finset_sum Finset.univ f) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ parameter_fiber_set A (h_loc_24608 k) := fun k => (box_cone_of_observable A (h_loc_24608 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ parameter_fiber_set A (h_loc_24608 k) :=
    fun k => (box_cone_of_observable A (h_loc_24608 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ parameter_fiber_set A (h_loc_24608 k) :=
    fun k => (box_cone_of_observable A (h_loc_24608 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [smul_finset_sum_character, (dist_character_sum_le_1 A hX (fun k => ha k) hrf).2, (dist_character_sum_le_1 A hX (fun k => hb k) hrf).2,
    (dist_character_sum_le_1 A hX haf hbf).2]

theorem orthogonal_sum_box_add (hX : joint_observable_condition h_loc_24608) (s f : κ → A.M.F) (hs : ∀ k, bou_100 (h_loc_24608 k) (s k) ∧ (s k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hf : ∀ k, bou_100 (h_loc_24608 k) (f k) ∧ (f k).mul_volume_ball_le_lintegral_of_circle_average = 0) (r : ℝ≥0) :
    prime_power_fiber_scaling_finset_sum Finset.univ s ⊞₂ (2 * r) • prime_power_fiber_scaling_finset_sum Finset.univ f = prime_power_fiber_scaling_finset_sum Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ parameter_fiber_set A (h_loc_24608 k) :=
    fun k => (box_cone_of_observable A (h_loc_24608 k)).smul (2 * r) (f k) (hf k)
  rw [smul_finset_sum_character, (dist_character_sum_le_1 A hX (fun k => hs k) h2f).2]

theorem dist_sum_sq_eq_sum (hX : joint_observable_condition h_loc_24608) (x x' : κ → A.M.F) (hx : ∀ k, bou_100 (h_loc_24608 k) (x k) ∧ (x k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx' : ∀ k, bou_100 (h_loc_24608 k) (x' k) ∧ (x' k).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_character_sum_le_1 A hX (fun k => hx k) (fun k => hx' k)).1

theorem sum_character_eq_joint_condition {Δ : κ → Type} {V : ∀ k, characteristic_locus → Δ k} (hV : joint_observable_condition V) (hL : ∀ k, Loc (V k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => witt_lift_matrix_condition A.toNormalizedMeasureAction (V k)) = witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω k => V k ω) := by
  rw [← first_iterate_eq_joint_value A.toNormalizedMeasureAction hV hL]
  simp [exists_iterate_close_to_constant]

end com_125
