import P.CoreParameterBound_M63966

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2

namespace auxiliary_power_growth

theorem span_insert_one_pow_mono {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem le_pow_of_two_le_base {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem exists_uniform_power_bound {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using span_insert_one_pow_mono hB hk

theorem mul_sq_mul_le_fourth_pow {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have spe_100 : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem cubic_sum_le_fourth_power {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := mul_sq_mul_le_fourth_pow h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem monomial_count_le_pow {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    monomial_count_bound_1 N s' W ≤ B ^ (6 * a + 4) := by
  unfold monomial_count_bound_1
  have hB1 : 1 ≤ B := by omega
  have h_le_5588 : 2 * W + 1 ≤ B ^ 4 := by have := cubic_sum_le_fourth_power hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left h_le_5588 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := span_insert_one_pow_mono hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := span_insert_one_pow_mono hB1 (by omega)
  have abv_100 : 6 ≤ B ^ 3 := le_pow_of_two_le_base 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul abv_100 h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem auxiliary_polynomial_le_power {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    auxiliary_monomial_count_bound N s' W ≤ B ^ (6 * a + 10) := by
  unfold auxiliary_monomial_count_bound
  have hc := monomial_count_le_pow hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : monomial_count_bound_1 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have h_lt_382 : 16 ≤ B ^ 4 := le_pow_of_two_le_base 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (monomial_count_bound_1 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ h_lt_382
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem reconstruction_weight_le {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : local_reconstruction_weight N W D l' ≤ B ^ 8 := by
  unfold local_reconstruction_weight
  have h2 : W + N + 2 ≤ B ^ 3 := by have := mul_sq_mul_le_fourth_pow hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := cubic_sum_le_fourth_power hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem polynomial_degree_le_cube {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : polynomial_degree_bound N g ≤
    B ^ 3 := by
  unfold polynomial_degree_bound
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem auxiliary_degree_le_power {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : reconstruction_degree_sum_bound N g W D l' ≤ B ^ 12 := by
  unfold reconstruction_degree_sum_bound
  have hB1 : 1 ≤ B := by omega
  have hcs := reconstruction_weight_le (by omega : a + 2 ≤ B) hN hW hD hl
  have polynomial_criterion_of_level_bounds := polynomial_degree_le_cube hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have h_le_8507 : B ^ 3 ≤ B ^ 8 := span_insert_one_pow_mono hB1 (by norm_num)
  have h_loc_20446 : B ^ 2 ≤ B ^ 8 := span_insert_one_pow_mono hB1 (by norm_num)
  have h_loc_7837 : 4 ≤ B ^ 8 := le_pow_of_two_le_base 8 (by omega) (by norm_num)
  have h_lt_382 : 16 ≤ B ^ 4 := le_pow_of_two_le_base 4 (by omega) (by norm_num)
  calc 4 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ h_lt_382
    _ = B ^ 12 := by ring

theorem pointed_extension_degree_le_power {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : pointed_extension_degree_bound N g W D l' ≤ B ^ 23 := by
  unfold pointed_extension_degree_bound
  have hB1 : 1 ≤ B := by omega
  have hcs := reconstruction_weight_le (by omega : a + 2 ≤ B) hN hW hD hl
  have polynomial_criterion_of_level_bounds := polynomial_degree_le_cube hB hN
  have h_le_8507 : B ^ 3 ≤ B ^ 8 := span_insert_one_pow_mono hB1 (by norm_num)
  have h_loc_7837 : 3 ≤ B ^ 8 := le_pow_of_two_le_base 8 (by omega) (by norm_num)
  have h1 : local_reconstruction_weight N W D l' + polynomial_degree_bound N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : polynomial_degree_bound N g + g + 2 ≤ 2 * B ^ 3 := by
    have := exists_uniform_power_bound hB1 (by norm_num : 1 ≤ 3)
    omega
  have h_loc_17159 : 600 ≤ B ^ 10 := le_pow_of_two_le_base 10 (by omega) (by norm_num)
  calc 100 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + 3) * (N + 1) ^ 2 * (polynomial_degree_bound N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ h_loc_17159
    _ = B ^ 23 := by ring

end auxiliary_power_growth

open auxiliary_power_growth in
theorem auxiliary_power_growth_holds : auxiliary_power_growth := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold core_parameter_bound power_growth_bound
  obtain ⟨B, h_arg_4920⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [h_arg_4920]
  have hB : a + g + 2 ≤ B := h_arg_4920.le
  have h_lt_297 : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have submodule_independence : 2 ≤ B := by omega
  have hvc := auxiliary_polynomial_le_power h_lt_297 hN hs hW
  have hvs := pointed_extension_degree_le_power hB hN hW hD hl
  have h_loc_15316 := auxiliary_degree_le_power hB hN hW hD hl
  have hcc := monomial_count_le_pow h_lt_297 hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h_loc_9582 : 8 ≤ B ^ 3 := le_pow_of_two_le_base 3 submodule_independence (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := span_insert_one_pow_mono hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ submodule_independence
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ submodule_independence
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := span_insert_one_pow_mono hB1 (by omega)
    omega
  · exact hvs.trans (span_insert_one_pow_mono hB1 (by omega))
  ·
    have h1 : reconstruction_degree_sum_bound N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : auxiliary_monomial_count_bound N s' W * pointed_extension_degree_bound N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (reconstruction_degree_sum_bound N g W D l' + 1) * (auxiliary_monomial_count_bound N s' W * pointed_extension_degree_bound N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h_loc_9582
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := span_insert_one_pow_mono hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := span_insert_one_pow_mono hB1 (by omega)
    have := hpos 2
    calc monomial_count_bound_1 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h_loc_9582
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := span_insert_one_pow_mono hB1 (by omega)
  ·
    have hc := mul_sq_mul_le_fourth_pow h_lt_297
    have ht := cubic_sum_le_fourth_power h_lt_297
    have h_le_7011 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := le_pow_of_two_le_base 2 submodule_independence (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 h_le_7011) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := span_insert_one_pow_mono hB1 (by omega)
  ·
    exact span_insert_one_pow_mono hB1 (by nlinarith)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
