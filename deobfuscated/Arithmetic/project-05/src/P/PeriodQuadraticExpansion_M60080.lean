module
public import P.ArithmeticProjectorCondition_M22359

public section

namespace Corollaries_1

open AbcStatement_1

private lemma natural_inequality_mono_1 {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma abs_cube_le_height (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma hall_bound_of_radical_estimate (ε K : ℝ) (hε : ε < 1 / 5) (hK : cubic_square_difference_bound ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (abs_cube_le_height x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

private lemma half_sub_fraction_eq (c : ℝ) (hc : 0 < c) :
    (1 - 5 * (1 / (36 * c + 5))) / 2 = 18 * c / (36 * c + 5) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  field_simp
  ring

private lemma period_quadratic_expansion (c : ℝ) (hc : 0 < c) :
    (1 + 1 / (36 * c + 5)) * ((36 * c + 5) / (18 * c)) = 2 + 1 / (3 * c) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  have h' : c ≠ 0 := hc.ne'
  field_simp
  ring

theorem dedekind_real_integer_estimate : discriminant_bound_condition_1 := by
  intro hInt h_loc_14065 K hK m x y hxy
  set ε : ℝ := 1 / ((szpiroIndex_1 m : ℝ) + 1) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have h_loc_4254 : ε = 1 / (36 * c + 5) := by
    rw [hε, hc, szpiroIndex_1]
    push_cast
    ring
  have hε0 : 0 < ε := by rw [h_loc_4254]; positivity
  have h_le_8804 : ε < 1 / 5 := by
    rw [h_loc_4254, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K' : ℕ := max (K (szpiroIndex_1 m)) 1 with hK'
  have hK1 : (1 : ℝ) ≤ K' := by exact_mod_cast le_max_right _ _
  have h_loc_4785 : NaturalInequalityAt_1 ε K' :=
    natural_inequality_mono_1 (hK (szpiroIndex_1 m)) (by exact_mod_cast le_max_left _ _)
  have h_loc_3049 : cubic_square_difference_bound ε K' := h_loc_14065 ε K' hε0 h_le_8804 hK1 (hInt ε K' h_loc_4785)
  set a : ℝ := (1 - 5 * ε) / 2 with ha
  have h_loc_14304 : a = 18 * c / (36 * c + 5) := by rw [ha, h_loc_4254]; exact half_sub_fraction_eq c hc0
  have ha0 : 0 < a := by rw [h_loc_14304]; positivity
  have h_le_4089 : a⁻¹ = (36 * c + 5) / (18 * c) := by rw [h_loc_14304, inv_div]
  have h_le_8223 : a⁻¹ ≤ 3 := by
    rw [h_le_4089, div_le_iff₀ (by positivity)]
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 + ε) * a⁻¹ = 2 + 1 / (3 * c) := by
    rw [h_le_4089, h_loc_4254]; exact period_quadratic_expansion c hc0
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have val_151 : 1 ≤ k := by
    have h : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hxy)
    rw [hk, ← Int.cast_abs]
    exact_mod_cast h
  have matrix_comparison_of_local_data : 0 < k := by linarith
  have h_loc_3471 : |(x : ℝ)| ^ a ≤ K' * k ^ (1 + ε) := hall_bound_of_radical_estimate ε K' h_le_8804 h_loc_3049 x y hxy
  have hK0 : (0 : ℝ) ≤ K' := by linarith
  have hconst : ((initial_growth_bound K m : ℕ) : ℝ) = (K' : ℝ) ^ (3 : ℝ) := by
    rw [initial_growth_bound, ← hK']
    push_cast
    exact (Real.rpow_natCast (K' : ℝ) 3).symm
  have h_le_1590 : (K' : ℝ) ^ a⁻¹ ≤ (K' : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 h_le_8223
  have hkle : k ^ (2 + 1 / (3 * c)) ≤ k ^ (2 + 1 / c) := by
    refine Real.rpow_le_rpow_of_exponent_le val_151 ?_
    have : 1 / (3 * c) ≤ 1 / c := one_div_le_one_div_of_le hc0 (by linarith)
    linarith
  rw [hconst]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K' * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h_loc_3471 (inv_nonneg.mpr ha0.le)
    _ = (K' : ℝ) ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg matrix_comparison_of_local_data.le _), ← Real.rpow_mul matrix_comparison_of_local_data.le]
    _ = (K' : ℝ) ^ a⁻¹ * k ^ (2 + 1 / (3 * c)) := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    _ ≤ (K' : ℝ) ^ (3 : ℝ) * k ^ (2 + 1 / c) :=
        mul_le_mul h_le_1590 hkle (Real.rpow_nonneg matrix_comparison_of_local_data.le _) (Real.rpow_nonneg hK0 _)

end Corollaries_1
