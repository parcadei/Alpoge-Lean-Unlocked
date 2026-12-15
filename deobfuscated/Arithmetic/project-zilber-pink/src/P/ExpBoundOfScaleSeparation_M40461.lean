module
public import P.PoleBoundData_M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Finset

private theorem geometric_sum_power_bound (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have ten_101 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [ten_101]
    nlinarith

private theorem exp_bound_of_scale_separation (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := geometric_sum_power_bound d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem polynomial_complexity_dominates_growth (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) ≤ combined_polynomial_complexity_bound s m κ d q t := by
  have hr : 1 ≤ marked_ideal_order q t ^ 4 := Nat.one_le_pow _ _ (by unfold marked_ideal_order; positivity)
  have hE : 1 ≤ arithmetic_growth_bound_1 q s (six_mul_shifted_parameter_product s q t) m κ := by unfold arithmetic_growth_bound_1; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ (d + 1) := by
    simp only [geometric_stage_bound]; nlinarith
  unfold combined_polynomial_complexity_bound theta_table_size
  set X := arithmetic_degree_bound_4 s (six_mul_shifted_parameter_product s q t) m + lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m
  set K' := arithmetic_growth_bound q m
  set G := geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ (d + 1)
  set R := marked_ideal_order q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem seven_index_weight_evaluation (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ)
    (blo_104 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w) ∧
      family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < marked_ideal_order q t := by unfold marked_ideal_order; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [family_evaluation, seven_index_weight]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (marked_ideal_order q t : ℝ) * ((q * h - A + o) / (marked_ideal_order q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) blo_104]
  nlinarith [mul_nonneg (mul_nonneg ho blo_104.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem finite_polynomial_family_bound : geometric_stage_weight_margin_bound := by
  intro d q t s m κ h o A w hd hq hh ho h_le_1971 _ _ j hj1 h_loc_2026
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have blo_104 : 0 < binary_monomial_value d q m h := by unfold binary_monomial_value; positivity
  obtain ⟨h_loc_4779, hlo_148⟩ := seven_index_weight_evaluation q t hq h o A (binary_monomial_value d q m h) w blo_104 hh ho
  have hk : 10 * (d : ℝ) * (2 * (arithmetic_growth_bound q m : ℝ) + 9 * d * q) ≤ (combined_polynomial_complexity_bound s m κ d q t : ℝ) := by
    exact_mod_cast polynomial_complexity_dominates_growth s m κ d q t hd hq
  simp only [recursive_weight_bound_1, geometric_stage_bound, arithmetic_growth_bound_1]
  push_cast
  set J := binary_monomial_value d q m h with h_loc_2352
  set χ := family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w)
  set K := (lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m : ℝ)
  set k := (combined_polynomial_complexity_bound s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := exp_bound_of_scale_separation d K κ hd' hK hκ i
  have analytic_geometry : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg analytic_geometry h_loc_4779, ?_⟩
  have hG : 8 ≤ G := by
    have h_loc_9582 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_le_4501 : J ≤ h * k := by
    rw [h_loc_2352, binary_monomial_value]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have matrix_comparison_of_local_data : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (arithmetic_growth_bound q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_loc_12468 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ matrix_comparison_of_local_data blo_104]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hlo_148 h_loc_4779 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_1971 (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_loc_12468
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key blo_104.le
    _ = G * (d * (h - o) / J) := by ring

end w_arith.ridout_form_condition
