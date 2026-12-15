module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V.EffectiveForm_1

private lemma prime_window_dominates_doubling {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma id_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (prime_window_dominates_doubling hG x)

private lemma window_add_estimate {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have local_valuation_transfer_of_variable_family := id_le_prime_power_window_1 hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := local_valuation_transfer_of_variable_family b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := prime_window_dominates_doubling    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (local_valuation_transfer_of_variable_family _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact prime_window_dominates_doubling hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num) b
    _ ≤ G' b := hG' b

theorem polynomial_intermediate_field_property : relative_dimension_condition_1 := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD h_le_7967
  obtain ⟨hme_100, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (poi_100 F K).encard + G n := hme_100 h_le_7967
    _ ≤ (G (prime_matrix_condition_of_siegel_geometry F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (prime_matrix_condition_of_siegel_geometry F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast window_add_estimate hL hgen

end Corollaries_1.Curves_1
