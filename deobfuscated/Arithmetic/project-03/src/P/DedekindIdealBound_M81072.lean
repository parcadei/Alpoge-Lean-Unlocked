module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Real

private theorem dedekind_ideal_bound_5 : exists_nat_pow_approx_and_exp_bound := by
  intro k lam δ J hk hδ blo_104 homogeneous_pred
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have h_le_6593 : 0 < lam := (exp_pos _).trans_le homogeneous_pred
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) h_le_6593]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le blo_104).trans hL) hk'.le)
  have h_loc_10152 : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log h_le_6593]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have h_loc_3603 : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast tangent_size_one_of_height_axioms, ?_, ?_, h_loc_3603, fun C₀ hC₀ => ?_⟩
  · rw [← h_loc_10152]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, h_loc_10152, pow_mul]; norm_num
  · have tan_101 : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le tangent_size_one_of_height_axioms
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA h_loc_3603 (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log tan_101]

private theorem number_field_growth_bound_1 : exists_nat_pow_sandwich_exp := by
  intro k δ J hk blo_104
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have dimension_eq_1 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have h_loc_5670 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have h_mem_542 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have h_loc_17049 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast dimension_eq_1.trans h_mem_542, h_mem_542, ?_, ?_⟩
  · rw [← h_loc_5670, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) h_loc_17049 _
  · rw [← h_loc_5670]
    exact pow_le_pow_left₀ (by positivity) h_mem_542 _

theorem real_absolute_value_estimate_1 : exists_nat_between_exponential_bounds := ⟨dedekind_ideal_bound_5, number_field_growth_bound_1⟩

end w_arith.scalar_extension_condition_1.FramePoleData
