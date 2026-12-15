module
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.Integral
open w_arith.V.EffectiveForm_1

def iterated_growth_height_bound (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : Num_100 G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((polynomial_presentation_property G hG).2.2.2.1 i j b b hij le_rfl)

private lemma prime_power_window_bound {G : ℕ → ℕ} (hG : Num_100 G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((polynomial_presentation_property G hG).2.2.2.2.2.1 b)

private lemma add_le_iterate_succ_of_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 k b x y (le_iterate_of_le_of_le hG k hx hi) (le_iterate_of_le_of_le hG k hy hj)).1

private lemma iterate_mul_iterate_le_succ {G : ℕ → ℕ} (hG : Num_100 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 k b x y (le_iterate_of_le_of_le hG k hx hi) (le_iterate_of_le_of_le hG k hy hj)).2.1

private lemma common_iterate_bound {G : ℕ → ℕ} (hG : Num_100 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 k b x y (le_iterate_of_le_of_le hG k hx hi) (le_iterate_of_le_of_le hG k hy hj)).2.2.1

private lemma map_and_succ_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 k b x x (le_iterate_of_le_of_le hG k hx hi)
    (le_iterate_of_le_of_le hG k hx hi)).2.2.2.2.2

theorem lift_dominates_degree_bound {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (iterated_growth_height_bound G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have h_loc_19712 : G d ≤ G^[0 + 1] (d + H) := map_and_succ_le_iterate hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    iterate_mul_iterate_le_succ hG 6 (prime_power_window_bound hG _ (10 ^ 4)) (add_le_iterate_succ_of_le_iterate_2 hG 5
      (iterate_mul_iterate_le_succ hG 4 (prime_power_window_bound hG _ 40400) (add_le_iterate_succ_of_le_iterate_2 hG 3 h_loc_19712 (prime_power_window_bound hG _ 1)))
      (prime_power_window_bound hG _ 1))
  have h_le_422 : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := map_and_succ_le_iterate hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    add_le_iterate_succ_of_le_iterate_2 hG 9 (add_le_iterate_succ_of_le_iterate_2 hG 4 (prime_power_window_bound hG _ 25)
      (iterate_mul_iterate_le_succ hG 3 (prime_power_window_bound hG _ 6) hH)) (iterate_mul_iterate_le_succ hG 8 (prime_power_window_bound hG _ 4) h_le_422)
  simp only [iterated_growth_height_bound]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at h_le_422 hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    iterate_mul_iterate_le_succ hG 11 (prime_power_window_bound hG _ 10100) (add_le_iterate_succ_of_le_iterate_2 hG 10 (prime_power_window_bound hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := add_le_iterate_succ_of_le_iterate_2 hG 12 (prime_power_window_bound hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    iterate_mul_iterate_le_succ hG 14 h_loc_19712 (add_le_iterate_succ_of_le_iterate_2 hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := iterate_mul_iterate_le_succ hG 8 (prime_power_window_bound hG _ 2) h_le_422
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    add_le_iterate_succ_of_le_iterate_2 hG 18 (add_le_iterate_succ_of_le_iterate_2 hG 17 (add_le_iterate_succ_of_le_iterate_2 hG 16 (add_le_iterate_succ_of_le_iterate_2 hG 12 hB' hH)
      (iterate_mul_iterate_le_succ hG 15 (prime_power_window_bound hG _ 2) hD)) h2g) (prime_power_window_bound hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    common_iterate_bound hG 23 (map_and_succ_le_iterate hG 22 (add_le_iterate_succ_of_le_iterate_2 hG 21 hd (iterate_mul_iterate_le_succ hG 20
      (prime_power_window_bound hG _ 100) (add_le_iterate_succ_of_le_iterate_2 hG 19 hA hE)))) (prime_power_window_bound hG _ 2)
  have hS := add_le_iterate_succ_of_le_iterate_2 hG 24 (add_le_iterate_succ_of_le_iterate_2 hG 9 h2g (prime_power_window_bound hG _ 20)) hsq
  have hT := add_le_iterate_succ_of_le_iterate_2 hG 27 (iterate_mul_iterate_le_succ hG 26 hd (add_le_iterate_succ_of_le_iterate_2 hG 25 hS
    (prime_power_window_bound hG _ 1))) (prime_power_window_bound hG (d + H) 5)
  exact (le_iterate_of_le_of_le hG 99 hT).trans (hG' _)

end Corollaries_1.Integral
