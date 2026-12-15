import P.BaseCondition_M61969
import P.Jump_M35996

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open w_arith.AllDegreesForm_1.height_bound_with_error

namespace arithmetic_hypothesis_3

theorem quartic_le_iterate {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.add_le_iterate_succ_of_le_iterate_2 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.pow_le_span_bounded_monomials hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_majorant g)) (by norm_num)
  exact hG.mat_101 hc hp

theorem prime_power_window_aux_bounds (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem pole_degree_le_of_mem (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end arithmetic_hypothesis_3

open arithmetic_hypothesis_3 in
theorem arithmetic_hypothesis_holds : arithmetic_hypothesis_3 := by
  intro h growth_duality_hypotheses_of_size_bounds G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((prime_power_window_aux_bounds N k a a' κ E _ (by omega)).trans (quartic_le_iterate hL.1 _)) (by norm_num),
    fun Γ k' hk' => h growth_duality_hypotheses_of_size_bounds N n k a a' κ E hn Γ k' ?_⟩
  exact (pole_degree_le_of_mem N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (quartic_le_iterate hL.1 _) (by norm_num)).trans hk')

end w_arith.Variants_1.number_field_valuation_comparison_condition_1
