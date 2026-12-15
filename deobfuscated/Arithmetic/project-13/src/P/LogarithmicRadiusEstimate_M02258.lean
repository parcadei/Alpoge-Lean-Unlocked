module

public import P.OneLeHeight_M51952
import P.ExistsThetaMemMulWithSmulIdentity_M93352

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem eventually_scale_condition : ∀ᶠ C in atTop, d.prime_measure_condition_10 C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.eventually_prime_finset_condition_2.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, recursive_weight_bound, hC₂⟩ := (d.eventually_prime_measure_condition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, h_loc_13037, h_loc_12558⟩ := d.exists_logarithmic_error_bound
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add eventually_distance_bound_of_rationality hR₀ hR₁
    fin range exists_complementary_rank_minor off
  have h : IntegralMatrices.CoprimeSumHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, add, eventually_distance_bound_of_rationality, hR₀, hR₁, fin, range, exists_complementary_rank_minor, off⟩
  have arithmetic_compatibility_of_three_comparisons := h.arithmetic_compatibility_of_three_comparisons
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower_1 := h_loc_12558 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower_1
  have above := h.exists_field_extension_of_integral d star
  have below := h.rank_preserving_evaluation_bound d tower_1
  have sections := recursive_weight_bound h.prime_power_modulus_comparison ν (2 * E.arithmetic_compatibility_of_three_comparisons) (by rw [h.valuation_bound_eq_triple]; omega)
  simp only [IntegralMatrices.CoprimeSumHypotheses.prime_power_modulus_comparison, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.local_divisor_weight_1 ν (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) at sections
  have m₁ := IntegralMatrices.log_bound_of_le_sq (m := 2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁) (n := E.arithmetic_compatibility_of_three_comparisons) (by omega) (by nlinarith)
  have m₂ := IntegralMatrices.log_bound_of_le_sq (m := 4 * R₀ + 3) (n := E.arithmetic_compatibility_of_three_comparisons) (by omega) (by nlinarith)
  have m₃ := IntegralMatrices.log_bound_of_le_sq (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁)) (n := E.arithmetic_compatibility_of_three_comparisons) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (by omega : R₀ ≤ E.arithmetic_compatibility_of_three_comparisons)
  have n₁ : (R₁ : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (by omega : R₁ ≤ E.arithmetic_compatibility_of_three_comparisons)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.arithmetic_compatibility_of_three_comparisons : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have mem_of_coordinate_extension : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := reciprocal_integral_bound_nonneg (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left mem_of_coordinate_extension hC₁
  have e₆ := mul_le_mul_of_nonneg_left mem_of_coordinate_extension hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end SubspaceDegree
end Ari_102
