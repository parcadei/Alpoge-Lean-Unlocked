import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_finite_set_bound : valued_intermediate_field_of_residue_comparison := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS h_loc_15485 hp exists_square_parameter_configuration
  have signed_level_action_growth_bounds := hA.mean L Ω t ht
  have lie_word_valuation_family := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have sequence_algebra_target_nonempty : ∀ i, is_bounded_subspace τ (S i) := fun i => lie_word_valuation_family.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, mul_volume_ball_le_lintegral_of_circle_average p * w i ≤
      weighted_subspace_height (ν i) ((S i).map (f i)) + (weighted_subspace_height τ (S (i + 1)) - weighted_subspace_height τ (S i)) := by
    intro i hi
    have q := lie_word_valuation_family.derivation_ratio_eq_shift τ (f i) (S i) (sequence_algebra_target_nonempty i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => exists_factor_cyclic_quotient (τ b) (f i) (S i)) ((S i).map (f i)) (exists_square_parameter_configuration i hi).1 q.1
    have hs : Isn_100 (w i • p) := Isn_100.map₂ signed_level_action_growth_bounds.both (fun x _ => w i * x) (by simp) hp hp
    have hm := signed_level_action_growth_bounds.valuation_extension_condition_77.mono signed_level_action_growth_bounds.both hs d.1 fun b => by
      have := (exists_square_parameter_configuration i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [signed_level_action_growth_bounds.valuation_extension_condition_77.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (mul_volume_ball_le_lintegral_of_circle_average p) (w i)]
  have hsum : mul_volume_ball_le_lintegral_of_circle_average p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, weighted_subspace_height (ν i) ((S i).map (f i)) + (weighted_subspace_height τ (S n) - weighted_subspace_height τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => weighted_subspace_height τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have form_nonneg_of_mem : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := h_loc_15485 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
