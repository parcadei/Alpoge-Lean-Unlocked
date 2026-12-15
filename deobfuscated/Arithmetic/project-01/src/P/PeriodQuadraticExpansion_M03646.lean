module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma natural_inequality_mono_1 {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma one_sub_scaled_fraction {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma period_quadratic_expansion {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [one_sub_scaled_fraction hδ, h2]
  field_simp
  ring

private lemma inverse_adjusted_exponent_le_seven {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [one_sub_scaled_fraction hδ, h2]
  linarith

private lemma le_rpow_inv_of_rpow_le {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have h_le_2509 : 0 ≤ N ^ b := rpow_nonneg hN b
  have h_lt_686 : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow h_lt_686.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK h_le_2509, ← rpow_mul hN]

private lemma szpiro_index_reciprocal (m : ℕ) :
    (1 : ℝ) / ((szpiroIndex_1 m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [szpiroIndex_1]
  push_cast
  field_simp
  ring

theorem dedekind_number_field_estimate_1 : dedekind_weight_condition := by
  intro hInt h_loc_14065 K hK m x y hxy h_loc_10644
  have hε := szpiro_index_reciprocal m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (szpiroIndex_1 m)) 1 : ℕ) : ℝ) with h_arg_12432
  have h_le_7422 : 1 ≤ K' := by
    rw [h_arg_12432]
    exact_mod_cast le_max_right _ _
  have log_height_nat_cast_le_finrank_mul : NaturalInequalityAt_1 (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact natural_inequality_mono_1 (hK _) (by rw [h_arg_12432]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have congruent_one_pow : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h_loc_3168 := h_loc_14065 _ _ hε0 congruent_one_pow h_le_7422 (hInt _ _ log_height_nat_cast_le_finrank_mul) x y hxy h_loc_10644
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := le_rpow_inv_of_rpow_le hM (Nat.cast_nonneg _) ha h_loc_3168
  rw [period_quadratic_expansion hδ] at h
  refine h.trans ?_
  have ten_101 : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le h_le_7422 (by exact_mod_cast inverse_adjusted_exponent_le_seven hδ hδ1)
  rw [rpow_natCast] at ten_101
  rw [sequence_threshold, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right ten_101 (rpow_nonneg (Nat.cast_nonneg _) _)

end Corollaries_1
