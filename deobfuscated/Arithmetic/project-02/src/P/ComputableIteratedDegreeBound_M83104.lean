import P.Local_M12374
import P.IterateAckLeSucc_M12325

namespace w_arith.V.EffectiveHeightBounds
open w_arith.E w_arith.V.EffectiveForm_1

def iterated_degree_bound_2 : ℕ → ℕ := jump_1^[9] fun b => ack (4 * b + 21) (b + 5)

theorem computable_iterated_degree_bound (h : bombieri_lang_height_conjecture) : Computable iterated_degree_bound_2 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump_1^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem iterated_jump_le_ackermann (b : ℕ) : exists_uniform_bound_of_induction (jump_1^[4] (jump_1^[4] (baseBound_1 constantZero_1 blockSize_1))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [exists_uniform_bound_of_induction, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((iterate_jump_le_ack base_bound_le_ack_iterate _ b).trans (iterate_ack_le_succ _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem degree_bound_of_block_condition (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (t : AdjoinHeightConditions) (base : iterate_field_degree_condition) (stable_lift_resolution_of_section_frames : resolution_of_theta_locus_and_coset_bound)
    (curve_equation_bounds : polynomial_bound_condition constantZero_1) (pass : block_size_condition blockSize_1) : minimal_polynomial_growth_condition iterated_degree_bound_2 := by
  obtain ⟨h₀, hc⟩ := base constantZero_1 blockSize_1 curve_equation_bounds pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := iterated_jump_le_ackermann
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [iterated_degree_bound_2, nine]
  generalize baseBound_1 constantZero_1 blockSize_1 = G at h₀ hc hA
  have reduction_lifts_iff_dvd_sub : StableLiftFamily (jump_1^[4] G) SmoothCenterResolutionWithNormalizedGap := fun _ h => stable_lift_resolution_of_section_frames _ _ ⟨h₀, h⟩ hc
  have loc := stable_lift_fourfold_jump k s (h₀.prime_power_window_iterate_jump_1 4) (stable_lift_iterate_one reduction_lifts_iff_dvd_sub)
  have h₈ := (h₀.prime_power_window_iterate_jump_1 4).prime_power_window_iterate_jump_1 4
  obtain ⟨hC, hle, -⟩ := t.exists_uniform_bound_of_induction s.mono _ h₈
  have good : Num_100 fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := transfer_of_polynomial_solution k s t h₈ loc _ hA
  replace loc : StableLiftFamily (fun b => ack (4 * b + 21) (b + 5)) Local_1 :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact arithmetic_growth_of_auxiliary_bounds k t ((good.prime_power_window_iterate_jump_1 _).prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 (good.prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 good loc _) _)
    (evaluation_condition_iterate_jump k s t (good.prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 good loc _) (finite_log_bound_iterate_jump k s t good loc free))

end w_arith.V.EffectiveHeightBounds
