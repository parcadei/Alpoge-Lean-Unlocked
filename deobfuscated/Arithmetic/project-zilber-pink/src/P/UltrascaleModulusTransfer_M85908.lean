module
public import P.SumCharacterEqJointCondition_M70864
public import P.EqOfModDivEq_M69774
public import P.BoxConeOfObservable_M48550
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ProjectionActionEqZeroOfLoc_M30268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem ultrascale_modulus_transfer {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (add_le_pow_add_succ : σ → ℕ)
    [∀ α, NeZero (add_le_pow_add_succ α)] (height_ratio_le : ∀ α, add_le_pow_add_succ α ∣ representation_mem_of_pair) (Ω : σ → ℕ)
    (h_loc_19129 : ∀ α, (characteristic_locus → ZMod (add_le_pow_add_succ α)) → w.A.M.F) (h_arg_10095 S : σ → (characteristic_locus → ZMod representation_mem_of_pair) → w.A.M.F)
    (h_mem_956 : ∀ α X, siegel_uniformization_1 X → bou_100 X (h_loc_19129 α X) ∧ (h_loc_19129 α X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_loc_22259 : ∀ α X, siegel_uniformization_1 X → bou_100 X (h_arg_10095 α X) ∧ (h_arg_10095 α X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hS : ∀ α X, siegel_uniformization_1 X → bou_100 X (S α X) ∧ (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) (r : ℝ≥0) {ρ : ℝ}
    (h_loc_19636 : ∀ α (X : characteristic_locus → ZMod representation_mem_of_pair), siegel_uniformization_1 X →
      dist ((h_loc_19129 α (change_modulus (add_le_pow_add_succ α) X) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / Ω α)) ⊞₂
          (h_arg_10095 α X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → characteristic_locus → ZMod representation_mem_of_pair) (hL : siegel_uniformization_1 fun ω k => L k ω) :
    dist ((prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k))) ⊞₂
          r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => h_arg_10095 k.1 (L k)) ⊞₂
          r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨h_loc_4062, h_loc_11844⟩ := joint_iff_marginals_and_independence.1 hL
  haveI wed_100 : ∀ k : σ × Fin N, NeZero (representation_mem_of_pair / add_le_pow_add_succ k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne representation_mem_of_pair)) (height_ratio_le k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (add_le_pow_add_succ k.1)))).ne'⟩
  have h_loc_4251 := (joint_iff_marginals_and_independence.1 (uniform_linear_family_estimate (fun k : σ × Fin N => add_le_pow_add_succ k.1) (fun k => representation_mem_of_pair / add_le_pow_add_succ k.1)
    (fun k => Nat.mul_div_cancel' (height_ratio_le k.1)) L hL)).1
  have h_loc_19563 : ∀ k : σ × Fin N, siegel_uniformization_1 (change_modulus (add_le_pow_add_succ k.1) (L k)) := fun k =>
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h_loc_4251 k)
  have h_loc_11553 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (h_loc_11844.1 k).comp (fun x : ZMod representation_mem_of_pair => x.val / Ω k.1)
  have h_loc_5259 : ∀ k : σ × Fin N, observable_relation (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have h_linIndep_46 : joint_observable_condition fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := joint_observable_condition.joint_observable_of_related h_loc_11844 h_loc_5259
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) :=
    (sum_character_eq_joint_condition w.A h_linIndep_46 h_loc_11553).symm
  have hcf : ∀ k : σ × Fin N, observable_relation (change_modulus (add_le_pow_add_succ k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [change_modulus, h]
  have ha : ∀ k : σ × Fin N, bou_100 (L k) (h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k))) ∧
      (h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k))).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨((h_mem_956 k.1 _ (h_loc_19563 k)).1).mono (hcf k), (h_mem_956 k.1 _ (h_loc_19563 k)).2⟩
  have hb : ∀ k : σ × Fin N, bou_100 (L k) (h_arg_10095 k.1 (L k)) ∧ (h_arg_10095 k.1 (L k)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k => h_loc_22259 k.1 _ (h_loc_4062 k)
  have hs : ∀ k : σ × Fin N, bou_100 (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k => hS k.1 _ (h_loc_4062 k)
  have hf : ∀ k : σ × Fin N, bou_100 (L k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ∧
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨(bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) (h_loc_11553 k)).mono (h_loc_5259 k), projection_action_eq_zero_of_loc _ (h_loc_11553 k)⟩
  rw [h_le_6571, joint_centered_observable_bound w.A h_loc_11844 _ _ _ ha hb hf r, orthogonal_sum_box_add w.A h_loc_11844 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, BoxCone (parameter_fiber_set w.A (L k)) := fun k => box_cone_of_observable w.A (L k)
  have hx : ∀ k : σ × Fin N, ((h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k)) ⊞₂
      r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_arg_10095 k.1 (L k) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1))) ∈ parameter_fiber_set w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ∈
      parameter_fiber_set w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := dist_sum_sq_eq_sum w.A h_loc_11844 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k)) ⊞₂
      r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_arg_10095 k.1 (L k) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    h_loc_19636 k.1 (L k) (h_loc_4062 k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | eva_108
  · have : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N => ((h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k)) ⊞₂
        r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_arg_10095 k.1 (L k) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1))))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := eva_108
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((h_loc_19129 k.1 (change_modulus (add_le_pow_add_succ k.1) (L k)) ⊞₂
        r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_arg_10095 k.1 (L k) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end com_125
