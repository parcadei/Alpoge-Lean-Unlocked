module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal

public theorem le_weighted_local_height {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {s : AbsoluteValueExtensionPoint} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t) : (t : ℝ≥0∞) ≤ weighted_local_height s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t => (t : ℝ≥0∞)) h)

public theorem extended_valuation_condition : core_hypothesis_12 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (le_weighted_local_height hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end w_arith.AbelianHeights_1.Dual
