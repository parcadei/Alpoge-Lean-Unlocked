import P.BaseCondition_M61969
import P.Jump_M35996

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open w_arith.AllDegreesForm_1.height_bound_with_error

namespace base_hypothesis

private theorem linear_le_effective_lift {G G' : ℕ → ℕ} (hL : w_arith.V.EffectiveForm_1.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.add_le_iterate_succ_of_le_iterate_2 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.thousand_le_majorant n)
  exact hL.le (hG.mat_101 h₂ h₁) (by norm_num)

end base_hypothesis

theorem basic_hypothesis_holds : base_hypothesis := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast base_hypothesis.linear_le_effective_lift hL (Fintype.card μ)

end w_arith.Variants_1.number_field_valuation_comparison_condition_1
