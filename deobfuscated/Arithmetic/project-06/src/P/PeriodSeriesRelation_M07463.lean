import P.Count_M51156
import P.TowerMonoRight_M64282

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition
open NaturalArithmetic

namespace finite_log_bound_of_estimate

variable {g x : ℕ}

theorem iterated_local_height_bound (S : ℕ) : Nat.log 2 ((local_log_height 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((local_log_height 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [local_log_height, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem size_depth_eq_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = tower_1 4 x := by
  rw [depth, hX]
  rfl

theorem ultrascale_error_bounds (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ submodule_dimension_bound_of_span (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [submodule_dimension_bound_of_span, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem genus_degree_le_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : genus_depth_size_bound g ≤ tower_1 4 (x + 1) := by
  have hc := (ultrascale_error_bounds hX).2.2.1
  rw [genus_depth_size_bound, depth, hX]
  have hs : tower_1 2 x + submodule_dimension_bound_of_span (g + 1) 2 ≤ tower_1 2 (x + 1) :=
    add_le_tower_succ (h := 1) le_rfl (le_tower_2 hc) le_rfl le_rfl
  exact (tower_mono_right 2 hs).trans_eq (tower_comp_eq_tower_add 2 (x + 1) 2)

theorem period_series_relation (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : count_1 g ≤ tower_1 5 (x + 2) := by
  rw [count_1]
  exact pow_le_tower_succ_1 (add_one_le_tower_of_le_of_add_one_le (genus_degree_le_tower hX) le_rfl)

theorem size_le_sevenfold_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (count_1 g + submodule_dimension_bound_of_span (count_1 g) 4) ≤ tower_1 7 (x + 7) := by
  have hc := period_series_relation hX
  have h_lt_190 := (ultrascale_error_bounds hX).1
  generalize count_1 g = C at hc ⊢
  rw [submodule_dimension_bound_of_span]
  have integral_finset : C + 1 ≤ tower_1 5 (x + 3) := add_one_le_tower_of_le_of_add_one_le hc (by omega)
  have h_loc_21473 : 1000 ≤ tower_1 5 x := le_tower_2 (le_trans (by norm_num) h_lt_190)
  have hm : 1000 * (C + 1) ≤ tower_1 5 (x + 4) := mul_le_tower_of_succ_le h_loc_21473 integral_finset (by omega) (by omega)
  have par_101 : 1000 * (C + 1) * (1000 * (C + 1)) ≤ tower_1 5 (x + 5) := mul_le_tower_of_succ_le hm hm (by omega) (by omega)
  have h_le_1907 : (1000 * (C + 1)) ^ 4 ≤ tower_1 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ tower_1 5 (x + 6) := mul_le_tower_of_succ_le par_101 par_101 (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ tower_1 5 (x + 7) := add_le_tower_succ hc h_le_1907 (by omega) (by omega)
  exact (tower_mono_right 2 hsum).trans_eq (tower_comp_eq_tower_add 5 (x + 7) 2)

theorem four_dimensional_moment_bound (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (count_1 g + 1) + Nat.log 2 (genus_positive_bound g : ℕ) + 3) ≤ tower_1 8 (x + 12) := by
  have h_lt_190 := (ultrascale_error_bounds hX).1
  have hc1 : count_1 g + 1 ≤ tower_1 5 (x + 3) := add_one_le_tower_of_le_of_add_one_le (period_series_relation hX) (by omega)
  have h1 : size (count_1 g + 1) ≤ tower_1 8 (x + 9) :=
    le_tower_mono ((tower_mono_right 2 hc1).trans_eq (tower_comp_eq_tower_add 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (genus_positive_bound g : ℕ) ≤ tower_1 8 (x + 9) := by
    rw [genus_positive_bound]
    refine (iterated_local_height_bound _).trans ?_
    have hS := size_le_sevenfold_tower hX
    generalize size (count_1 g + submodule_dimension_bound_of_span (count_1 g) 4) = S at hS ⊢
    have valuation_extension_6 : S ≤ tower_1 8 (x + 7) := le_tower_mono hS (by norm_num) le_rfl
    have h_le_950 : 2 ^ S ≤ tower_1 8 (x + 7) := pow_le_tower_succ_1 hS
    have hS2 : S * 2 ^ S ≤ tower_1 8 (x + 8) := mul_le_tower_of_succ_le valuation_extension_6 h_le_950 (by omega) (by omega)
    exact mul_le_tower_of_succ_le hS2 valuation_extension_6 (by omega) (by omega)
  have h3 : 3 ≤ tower_1 8 x := le_tower_2 (le_trans (by norm_num) h_lt_190)
  have h12 : size (count_1 g + 1) + Nat.log 2 (genus_positive_bound g : ℕ) ≤ tower_1 8 (x + 10) :=
    add_le_tower_succ h1 h2 (by omega) (by omega)
  have hsum : size (count_1 g + 1) + Nat.log 2 (genus_positive_bound g : ℕ) + 3 ≤ tower_1 8 (x + 11) :=
    add_le_tower_succ h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ tower_1 8 (x + 11) := by
    rw [size_depth_eq_tower hX]
    exact le_tower_mono le_rfl (by norm_num) (by omega)
  exact mul_le_tower_of_succ_le hd hsum (by omega) (by omega)

theorem rational_family_bound_le_tower (hF : CoprimeSumHypotheses.siegel_generator_iteration_bounds) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : rational_family_bound g ≤ tower_1 8 (x + 13) := by
  obtain ⟨h_lt_190, hg, -, hE⟩ := ultrascale_error_bounds hX
  have hβ := genus_degree_le_tower hX
  have hG := (hF 0).2.1 9 (2 ^ genus_depth_size_bound g)
  rw [rational_family_bound, iterated_growth_bound]
  generalize genus_depth_size_bound g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have submodule_independence : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have h_loc_2926 : β + 1 + 1 ≤ tower_1 4 (x + 3) := add_one_le_tower_of_le_of_add_one_le (add_one_le_tower_of_le_of_add_one_le hβ le_rfl) le_rfl
  have submodule_criterion_eq : E ≤ tower_1 4 x := le_tower_2 hE
  have ten_101 : (0 + 2 ^ β + 2) ^ E ≤ tower_1 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left submodule_independence E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ tower_1 5 (x + 4) := pow_le_tower_succ_1 (mul_le_tower_of_succ_le h_loc_2926 submodule_criterion_eq (by omega) (by omega))
  have h_le_2615 := hG.trans ten_101
  generalize (CoprimeSumHypotheses.power_growth_bound 0)^[9] (2 ^ β) = F at h_le_2615 ⊢
  have hB : 2 ^ β ≤ tower_1 5 (x + 1) := pow_le_tower_succ_1 hβ
  have h1 : 2 ^ β * F ≤ tower_1 5 (x + 5) := mul_le_tower_of_succ_le hB h_le_2615 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ tower_1 5 (x + 6) :=
    add_le_tower_succ (le_tower_2 (le_trans (by norm_num) h_lt_190)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ tower_1 5 (x + 7) := mul_le_tower_of_succ_le hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ tower_1 5 (x + 8) :=
    add_le_tower_succ (le_tower_2 (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ tower_1 5 (x + 9) := add_one_le_tower_of_le_of_add_one_le h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ tower_1 5 (x + 10) := mul_le_tower_of_succ_le h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ tower_1 5 (x + 11) := mul_le_tower_of_succ_le hq hq (by omega) (by omega)
  have h_le_491 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ tower_1 5 (x + 12) :=
    mul_le_tower_of_succ_le hq4 h5 (by omega) (by omega)
  have abv_100 : 10 ^ 15 * (p + 1) ^ 5 ≤ tower_1 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ tower_1 5 (x + 13) := mul_le_tower_of_succ_le (le_tower_2 h_lt_190) h_le_491 (by omega) (by omega)
  exact (tower_mono_right 3 abv_100).trans_eq (tower_comp_eq_tower_add 5 (x + 13) 3)

end finite_log_bound_of_estimate

open finite_log_bound_of_estimate in
theorem finite_log_bound_11 : LogarithmicHeights_1.finite_log_bound_of_estimate := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower_1 8 (x + 12) := four_dimensional_moment_bound hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_le_3817 : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [genus_bound_2]
    exact (mul_le_tower_of_succ_le hc (rational_family_bound_le_tower hF hX) (by omega) (by omega)).trans (tower_mono_right 8 h_le_3817)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h_le_5148 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [degree_growth_bound, genus_bound_2]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ tower_1 2 (m + 1) := mul_le_tower_of_succ_le (le_tower_2 hn) (le_tower_2 hn) (by omega) (by omega)
    have h2 : n * n * n ≤ tower_1 2 (m + 2) := mul_le_tower_of_succ_le h1 (le_tower_2 hn) (by omega) (by omega)
    have h_loc_14487 : 10 ^ 4 * n ^ 3 ≤ tower_1 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ tower_1 2 (m + 3) := mul_le_tower_of_succ_le (le_tower_2       h4) h2 (by omega) (by omega)
    have ten_101 : 2 ^ (10 ^ 4 * n ^ 3) ≤ tower_1 4 (m + 3) :=
      le_tower_mono (pow_le_tower_succ_1 h_loc_14487) (by norm_num) le_rfl
    have exh_100 : genus_depth_size_bound g + 1 ≤ tower_1 4 (m + 3) := add_one_le_tower_of_le_of_add_one_le (genus_degree_le_tower hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (genus_depth_size_bound g + 1) ≤ tower_1 4 (m + 4) :=
      mul_le_tower_of_succ_le ten_101 exh_100 (by omega) (by omega)
    have h_loc_19495 : tower_1 4 (2 ^ (10 ^ 4 * n ^ 3) * (genus_depth_size_bound g + 1)) ≤ tower_1 8 (m + 12) :=
      le_tower_mono ((tower_mono_right 4 hA).trans_eq (tower_comp_eq_tower_add 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ tower_1 8 (m + 12) := le_tower_mono hc le_rfl (by omega)
    exact (mul_le_tower_of_succ_le hc' h_loc_19495 (by omega) (by omega)).trans (tower_mono_right 8 h_le_5148)
  · rw [size_depth_eq_tower hX]
    exact le_tower_2 (ultrascale_error_bounds hX).2.1
  · rw [genus_bound_2, genus_degree_bound_3]
    refine tower_mono_right 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end w_arith.LogarithmicHeights_1
