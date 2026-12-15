module
public import P.IntegralHeightCondition_M15122
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

theorem iterated_growth_bounds_2 {G : ℕ → ℕ} (hG : Num_100 G) {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    n * G (2 * n + r + 6) + 2 * n + 4 ≤ G^[99] (n + r) ∧
    G n ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ G^[99] (n + r) ∧
    2 * (2 * n + r + 7) * G n + n + 1 ≤ G^[99] (n + r) := by
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := polynomial_presentation_property G hG
  obtain ⟨b, hb⟩ : ∃ b, b = n + r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * n + r + 7 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have h_le_888 : G (2 * n + r + 6) ≤ G a := hG.1 (by omega)
  have up : ∀ {x : ℕ} (i j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b :=
    fun i j hx hij => hx.trans (hmono i j b b hij le_rfl)
  have form_nonneg_of_mem : n ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hsq : 2 * b + 7 ≤ (b + 2) ^ 2 := by nlinarith
  have harnack_imaginary_part : a ≤ G^[1] b := by
    rw [Function.iterate_one]
    calc a ≤ 2 * b + 7 := by omega
      _ ≤ (b + 2) ^ 2 := hsq
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  have h_le_7775 : G n ≤ G^[3] b := up 1 3 (h_arg_3746 0 b n n form_nonneg_of_mem form_nonneg_of_mem).2.2.2.2.2 (by omega)
  have analytic_germ_condition_holds : a ≤ G^[3] b := up 1 3 harnack_imaginary_part (by omega)
  have hn3 : n ≤ G^[3] b := up 0 3 form_nonneg_of_mem (by omega)
  have h_le_2568 : G a ≤ G^[3] b := up 2 3 (h_arg_3746 1 b a a harnack_imaginary_part harnack_imaginary_part).2.2.2.2.2 (by omega)
  have h_loc_13632 : 2 * a ≤ G^[4] b := by rw [two_mul]; exact (h_arg_3746 3 b a a analytic_germ_condition_holds analytic_germ_condition_holds).1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n * G a ≤ G^[4] b := (h_arg_3746 3 b n _ hn3 h_le_2568).2.1
    have h2 : n * G a + a ≤ G^[5] b := (h_arg_3746 4 b _ a h1 (up 3 4 analytic_germ_condition_holds (by omega))).1
    calc n * G (2 * n + r + 6) + 2 * n + 4 ≤ n * G a + a := by
          have := Nat.mul_le_mul_left n h_le_888; omega
      _ ≤ G^[5] b := h2
      _ ≤ G^[99] b := up 5 99 le_rfl (by omega)
  · have h1 : G n ^ (2 * a) ≤ G^[5] b := (h_arg_3746 4 b _ _ (up 3 4 h_le_7775 (by omega)) h_loc_13632).2.2.1
    have h2 : G n ^ (2 * a) * n ≤ G^[6] b := (h_arg_3746 5 b _ _ h1 (up 3 5 hn3 (by omega))).2.1
    have h3 : G n ^ (2 * a) * n * (2 * a) ≤ G^[7] b := (h_arg_3746 6 b _ _ h2 (up 4 6 h_loc_13632 (by omega))).2.1
    have h4 : a * G a ≤ G^[4] b := (h_arg_3746 3 b _ _ analytic_germ_condition_holds h_le_2568).2.1
    have h5 : 2 * (a * G a) ≤ G^[5] b := by rw [two_mul]; exact (h_arg_3746 4 b _ _ h4 h4).1
    have abv_100 : 2 ^ (2 * (a * G a)) ≤ G^[7] b := up 6 7 (h_arg_3746 5 b _ _ h5 h5).2.2.2.1 (by omega)
    have h7 : G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) ≤ G^[8] b := (h_arg_3746 7 b _ _ h3 abv_100).2.1
    have h_loc_11285 : 3 ^ (a * G a) ≤ 2 ^ (2 * (a * G a)) := by
      rw [pow_mul (2 : ℕ) 2 (a * G a)]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _
    calc G n ^ (2 * a) * n * 16 * 3 ^ (a * G a)
        ≤ G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) := by
          gcongr; omega
      _ ≤ G^[8] b := h7
      _ ≤ G^[99] b := up 8 99 le_rfl (by omega)
  · have h1 : 2 * a * G n ≤ G^[5] b := (h_arg_3746 4 b _ _ h_loc_13632 (up 3 4 h_le_7775 (by omega))).2.1
    have h2 : 2 * a * G n + a ≤ G^[6] b := (h_arg_3746 5 b _ _ h1 (up 3 5 analytic_germ_condition_holds (by omega))).1
    calc 2 * a * G n + n + 1 ≤ 2 * a * G n + a := by omega
      _ ≤ G^[6] b := h2
      _ ≤ G^[99] b := up 6 99 le_rfl (by omega)

end Corollaries_1.Integral
