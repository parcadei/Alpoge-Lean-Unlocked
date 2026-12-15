module
public import P.Jump_M35996

@[expose] public section

namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open w_arith.V.EffectiveForm_1

variable {G G' : ℕ → ℕ}

theorem window_dimension_le_iterate (hG : Num_100 G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have ten_101 : t ^ n ≤ G^[1] g := hG.pow_le_span_bounded_monomials (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.add_two_le_majorant_1 g
    rw [Function.iterate_one]
    omega
  have h_le_6398 : n + M ≤ G^[2] g :=
    hG.lev_100 (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.mat_101 htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.lev_100 h_le_6398 h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.lev_100 (hG.up ten_101 (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.lev_100 hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem growth_iterates_le_majorant (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have h_le_5658 : G (G (G^[8] g)) ≤ G^[10] g := hG.apply_le_iterate_succ hA
  have ten_101 : t ^ n ≤ G^[1] g := hG.pow_le_span_bounded_monomials (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans ten_101) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.factorial_mul_exp_pow_le hA
  refine ⟨hL.le (hG.lev_100 hc' hfac) (by norm_num), hL.le h_le_5658 (by norm_num), hL.le hA (by norm_num),
    (hG.weight_lt_of_boundary_bound _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.weight_lt_of_boundary_bound _)⟩

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
