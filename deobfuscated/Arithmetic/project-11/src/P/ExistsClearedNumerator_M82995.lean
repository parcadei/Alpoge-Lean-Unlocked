import P.FoldPolynomialValues_M17556
import P.DegreeBoundListInduction_M31941

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

private theorem sixth_pow_le_shifted_tenth (x : ℝ) (hx : 0 ≤ x) : 3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem exists_cleared_numerator : bounded_polynomial_numerator_exists := by
  intro K _ _ δ Λ L M i Ω _ _ IterateGrowthBounds y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
          (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [value_1] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := degree_and_coeff_bounds M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨projective_polynomial_transform M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine sized_of_degree_height_bounds (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have hlo_156 := sixth_pow_le_shifted_tenth (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have abv_100 : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * bivariate_polynomial_height_1 A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (bivariate_height_le_of_sized hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (Real.exp
          (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hlo_156 hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := iterate_value_algebra_compatibility M i IterateGrowthBounds y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end ExplicitBounds_1.NumberFieldPlaces_1
