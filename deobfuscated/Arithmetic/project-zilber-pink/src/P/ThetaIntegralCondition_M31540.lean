import Mathlib
import P.WittCoordinateLift_M25747

set_option autoImplicit false

namespace finite_scale_index.BinaryPolynomial_1

theorem theta_integral_condition (S : DerivationEmbeddingInvariance) : theta_system_admissibility_criterion S := by
  intro h_loc_2605 hE hC hA D U₀ aeval_factorization
  obtain ⟨sum_sub_add_eq_card_mul, hcs⟩ := h_loc_2605 D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ aeval_factorization
  obtain ⟨coeff_add_2, hca⟩ := hA D U₀ aeval_factorization
  refine ⟨cc + ce + coeff_add_2, fun y hy k η combine_arithmetic_bounds h_loc_2362 => ?_⟩
  obtain ⟨⟨𝔢, U, h_mem_1416⟩, -, -, h_loc_20523⟩ := hcs y combine_arithmetic_bounds.1
  obtain ⟨N, hN, h_le_6503⟩ := hcc y hy k η combine_arithmetic_bounds h_loc_2362
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 combine_arithmetic_bounds h_loc_2362 h_mem_1416.1
  obtain ⟨N'', h_loc_21775, h_arg_5057⟩ := hca y hy k η combine_arithmetic_bounds h_loc_2362 U 𝔢 h_mem_1416
  refine ⟨N * N' * N'', (h_loc_20523 𝔢 U h_mem_1416).2.2 N N' N'' hN hN' h_loc_21775, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_loc_2362.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_le_6503 hN'le (by positivity) (pow_nonneg hX _)) h_arg_5057 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end finite_scale_index.BinaryPolynomial_1
