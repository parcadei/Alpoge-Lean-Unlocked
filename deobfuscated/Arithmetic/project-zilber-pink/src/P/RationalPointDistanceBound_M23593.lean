module

public import P.SumModelLevelIntegralLe_M30969
public import P.SumModelLevelIntegrals_M82209
public import P.FiniteExceptionalFiberBound_M10088

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem rational_point_distance_bound {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (h_ne_zero_489 : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.uniform_polynomial_criterion ((u : ℚ), 1)) (hu' : D.uniform_polynomial_criterion ((u' : ℚ), 1)) :
    dist ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
        ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * valuation_neighborhood_condition P D.exi_107 (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := integral_model_level_shift P D u hq (R₀ + 1)
  generalize h_arg_579 : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize h_arg_6165 : (∫ a, model_level_integral P (D.exi_107.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← h_arg_6165]
    exact MeasureTheory.integral_nonneg fun a => model_level_integral_nonneg_1 P _ _ _
  have h_ne_zero_368 : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.uniform_polynomial_criterion ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((t : ℚ), 1)).exists_maximal_ideal_of_valuation))
        ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using h_ne_zero_368
    · rw [← h_arg_6165]
      exact finite_exceptional_fiber_bound P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← h_arg_579]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 h_ne_zero_489
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have h_loc_16003 := dist_triangle_right ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
    ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation))
    ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation))
  have has_matrix_derivative_at_ratio := dist_nonneg (x := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
    (y := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation))
  have ha0 := dist_nonneg (x := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
    (y := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation))
  have analytic_polynomial_condition_of_special_linear := dist_nonneg (x := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation))
    (y := (A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation))
  generalize dist ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
    ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation)) = d at h_loc_16003 has_matrix_derivative_at_ratio ⊢
  generalize dist ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation))
    ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation)) = a at h_loc_16003 ha ha0
  generalize dist ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u' : ℚ), 1)).exists_maximal_ideal_of_valuation))
    ((A.pl P).exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation)) = b at h_loc_16003 hb analytic_polynomial_condition_of_special_linear
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio h_loc_16003 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have h_loc_4634 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by exact_mod_cast valuation_bound_le_mul D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * ((R₀ + 1 : ℕ) : ℝ) * valuation_neighborhood_condition P D.exi_107 (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * ((R₀ + 1 : ℕ) : ℝ) * valuation_neighborhood_condition P D.exi_107 (u : ZMod P) q) / q) / k =
      8 * q * (D.arithmetic_compatibility_of_three_comparisons / k) + 4 * (R₀ + 1) * valuation_neighborhood_condition P D.exi_107 (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ h_lt_380]; linarith
  have h4 : 8 * (q : ℝ) * (D.arithmetic_compatibility_of_three_comparisons / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end com_125
