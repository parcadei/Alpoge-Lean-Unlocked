module

public import P.FiniteValuationEstimate_M55688
import P.FiniteFamilyConvexHullBound_M59660
import P.SiegelPowNeZero_M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem flat_bound_of_surjective_tests (F : Flat) [Nonempty V] {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → double_block_equiv) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → double_block_equiv),
      Function.Surjective node →
      s + (∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b)) * Real.log (Fintype.card W) ≤
        F.val (is_term_eval_section (T.siegel_node_weight node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) := by
  rcases (half_support_integral_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, eva_108, hle⟩ := differential_section_estimate F h0 hy hε
    exact ⟨ν, hν, u, θ, hθ, eva_108, le_trans (by gcongr; exact FiniteFamilies.log_card_le_section_value F h0 hy h) hle⟩
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (dist_le_set_bound (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (half_support_integral_eq_range y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [recursive_specialization, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, singleton_content_eq_zero],
    zero_mul, add_zero, F.number_field_polynomial_of_local_data _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  obtain ⟨u, θ, hθ, eva_108⟩ := FiniteFamilies.exists_binary_nonvanishing_specialization (FiniteCounting_1.siegel_pow_ne_zero h0 1)
  refine ⟨1, one_pos, u, θ, hθ, eva_108, ?_⟩
  rw [F.number_field_polynomial_of_local_data _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith

end Ari_102.FiniteConfigurations
