module

public import P.GenericPointDegreeComparison_M86723
public import P.MeasurableOfCompatibleReduction_M70417
public import P.BoundedProfileSupport_M53435
public import P.MeasurableStepComp_M10748
public import P.IntegralPairZeroRight_M75418

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem weighted_prime_interval_estimate (sh : G → ℕ → ℝ) (h_loc_20222 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |shift_profile_1 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_loc_18130 : l < L) (int_109 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ))
    (blo_104 : ∀ τ, prime_power_window_iterate_jump_1 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_mem_1963 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_loc_17776 : ∀ τ, compatible_reduction_step η' (P τ)) :
    shifted_function_average sh K₀ l F + interval_log_integral l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      shifted_correlation sh K₀ Z (2 * L) (F + P) (F + P) := by
  have h_lt_325 : 0 < L := lt_of_le_of_lt hl h_loc_18130
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_ne_zero_193 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_mem_1963 τ u⟩
  rw [PrimeAverages_3.compatible_reduction_bound sh K₀ Z (2 * L) hη F P F P h_arg_11102 h_loc_17776 h_arg_11102 h_loc_17776 h_ne_zero_193 hPb h_ne_zero_193 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans int_109
  have h_mem_1663 := PrimeAverages_3.bounded_profile_support sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs h_arg_11102
  have h_loc_4848 := PrimeAverages_3.weighted_count_error_bound sh h_loc_20222 K₀ C hC hη hl h_loc_18130 int_109 F P hF0 hFn hFs h_arg_11102 blo_104 hP0 h_mem_1963 hPs
    h_loc_17776
  have h_loc_22416 := PrimeAverages_3.integral_pair_zero_right sh K₀ Z (2 * L) h_loc_18130.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have h_loc_18133 := PrimeAverages_3.integral_self_nonneg sh h_loc_20222 K₀ Z (2 * L) (by linarith) P hP0
  rw [h_mem_1663, h_loc_22416]
  linarith

theorem weighted_prime_sum_expansion (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    shifted_correlation sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * prime_weighted_average p c Z U f := by
  simp only [shifted_correlation, prime_weighted_average, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end ExtendedRiemannHypothesis_1
