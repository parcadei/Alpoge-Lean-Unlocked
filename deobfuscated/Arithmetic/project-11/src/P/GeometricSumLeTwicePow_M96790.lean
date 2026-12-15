import P.TsumProdFinEqProdTsum_M60500
import Q.AdBracketEigenvalueAdd_M15210

open scoped ENNReal
open Finset

namespace w_arith.witt_lift_polynomial_condition

theorem inv_one_sub_eq_of_real {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using MultivariatePolynomial_2.TranslatedThresholdFamily.inv_one_sub_pow_eq_of_real hr one_pos

theorem of_real_geometric_ratio {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [inv_one_sub_eq_of_real hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem tsum_weighted_geometric_1 {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have exists_log_height_bound_of_monic : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := MultivariatePolynomial_2.TranslatedThresholdFamily.to_real_lt_one hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h_loc_5629 : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal exists_log_height_bound_of_monic]
  simp_rw [h_loc_5629]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, inv_one_sub_eq_of_real hr,
    ← ENNReal.ofReal_toReal exists_log_height_bound_of_monic, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem tsum_multi_index_weighted_geometric {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [tsum_prod_fin_eq_prod_tsum n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases wed_100 : v = j
    · subst wed_100
      simp [tsum_weighted_geometric_1 (hr v)]
    · simp [wed_100, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem one_div_sub_one_le {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem geometric_sum_le_twice_pow {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def indexed_extended_weight (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  tangent_minor_cross_identity p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def filtration_scale (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((indexed_extended_weight p m T j).toReal / (1 - (indexed_extended_weight p m T j).toReal))

private theorem discriminant_factor_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    indexed_extended_weight p m T j < 1 :=
  pow_lt_one₀ zero_le (tangent_minor_ratio_lt_one hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem complexity_eq_prod (p m : ℕ) (T : ℝ) :
    lie_word_functional_of_graph_condition p m T = ∏ j, (1 - indexed_extended_weight p m T j)⁻¹ :=
  tsum_weighted_geometric _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem geometric_weighted_sum {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (compare_local_measure_profiles p α : ℝ≥0∞) * tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (indexed_extended_weight p m T j * (1 - indexed_extended_weight p m T j)⁻¹) *
        ∏ v, (1 - indexed_extended_weight p m T v)⁻¹ := by
  have h_loc_17619 : ∀ α : Fin m → ℕ, tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α = ∏ j, indexed_extended_weight p m T j ^ α j := by
    intro α
    simp only [finsum_over_fiber_eq_base_add_ite, indexed_extended_weight, ← pow_mul, prod_pow_eq_pow_sum]
  have h_loc_7700 : ∀ α : Fin m → ℕ, (compare_local_measure_profiles p α : ℝ≥0∞) * tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, indexed_extended_weight p m T v ^ α v) := by
    intro α
    rw [h_loc_17619, compare_local_measure_profiles, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h_loc_7700]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, tsum_multi_index_weighted_geometric _ (discriminant_factor_lt_one hp hT) j]
  ring

private theorem local_exponential_weight_nonneg {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ filtration_scale p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (MultivariatePolynomial_2.TranslatedThresholdFamily.to_real_lt_one (discriminant_factor_lt_one hp hT j)).le))

private theorem geometric_ratio_to_real (p m : ℕ) (T : ℝ) (j : Fin m) :
    (indexed_extended_weight p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [indexed_extended_weight, tangent_minor_cross_identity, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem geometric_mean_lower_bound {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ filtration_scale p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (one_div_sub_one_le hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [filtration_scale, geometric_ratio_to_real]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem harmonic_le_sum_geometric_means {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, filtration_scale p m T j := by
  have h_le_1261 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => geometric_mean_lower_bound hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have h_loc_7334 : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have h_loc_24468 := geometric_sum_le_twice_pow (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, h_loc_7334] at h_le_1261
  linarith

theorem extended_norm_estimate : extended_norm_bound_1 := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, filtration_scale p m T j, sum_nonneg fun j _ => local_exponential_weight_nonneg hp hT j,
    harmonic_le_sum_geometric_means hp hT, ?_⟩
  · rw [complexity_eq_prod]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [complexity_eq_prod]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (discriminant_factor_lt_one hp hT j)).ne'
  · rw [geometric_weighted_sum hp hT, complexity_eq_prod,
      ENNReal.ofReal_sum_of_nonneg fun j _ => local_exponential_weight_nonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [filtration_scale, ENNReal.ofReal_mul (by positivity),
      of_real_geometric_ratio (discriminant_factor_lt_one hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end w_arith.witt_lift_polynomial_condition
