module

public import P.FiniteValuationEstimate_M55688
import P.FiniteFamilyConvexHullBound_M59660

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem flat_bound_of_surjective_tests (F : Flat) [Nonempty V] {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → double_block_equiv) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → double_block_equiv), Function.Surjective node →
      s + (∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b)) * Real.log (Fintype.card W) ≤
        F.val (is_term_eval_section (T.siegel_node_weight node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) := by
  rcases (half_support_integral_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, eva_108, com_102⟩ := differential_section_estimate F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, eva_108, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) com_102⟩
    linarith [FiniteFamilies.log_card_le_section_value F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, half_support_integral_eq_range]
    exact dist_le_set_bound (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have h_loc_20633 : ∀ b : B, recursive_specialization id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.number_field_polynomial_of_local_data _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [h_loc_20633, singleton_content_eq_zero, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, eva_108⟩ := FiniteFamilies.exists_binary_nonvanishing_specialization (FiniteFamilies.siegel_pow_ne_zero h0 1)
  exact ⟨1, one_pos, u, θ, hθ, eva_108, le_trans (by simp only [Nat.cast_one]; linarith) (F.nonneg_of_invariant_approximation _)⟩

end Ari_102.FiniteConfigurations
