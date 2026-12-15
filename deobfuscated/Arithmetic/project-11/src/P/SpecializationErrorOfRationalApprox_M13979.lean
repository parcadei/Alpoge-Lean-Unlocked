import P.NormHomogenize_M40701

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

theorem specialization_error_of_rational_approx {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * |α - x / y|) := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y ≠ 0 :=
      PolynomialSubstitution_21.homogenized_eval_ne_zero hfd hd hirr x y hy.ne'
  have coefficient_norm_4 : 1 ≤ coefficientNorm_1 f := by
    rw [← PolynomialSubstitution_21.norm_homogenize d f]
    apply PolynomialSubstitution_21.one_le_torsion_complexity
    intro h
    apply hF0
    rw [h]
    simp [exists_partial_specialization_lift]
  have h_loc_15026 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_loc_3810 : |α| ≤ coefficientNorm_1 f := PolynomialSubstitution_21.abs_root_le_coefficient_norm hfd (by omega) eq_zero_of_rat_mul_integral coefficient_norm_4 h_loc_15026
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm_1 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := PolynomialSubstitution_21.eval_sub_eval_le hfd
      (by linarith : (1 : ℝ) ≤ coefficientNorm_1 f + 1) hrR (by linarith : |α| ≤ coefficientNorm_1 f
      + 1)
  rw [h_loc_15026, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have wed_100 := PolynomialSubstitution_21.eval_homogenization_eq_pow_mul_eval (K := ℝ) hfd.le x y hY.ne'
  rw [wed_100, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem algebraic_approximation_lower_bound {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y ≠ 0 :=
      PolynomialSubstitution_21.homogenized_eval_ne_zero hfd hd hirr x y hy.ne'
  have coefficient_norm_4 : 1 ≤ coefficientNorm_1 f := by
    rw [← PolynomialSubstitution_21.norm_homogenize d f]
    apply PolynomialSubstitution_21.one_le_torsion_complexity
    intro h
    apply hF0
    rw [h]
    simp [exists_partial_specialization_lift]
  have h_loc_9470 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h_loc_13761 : 0 < (d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < coefficientNorm_1 f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm_1 f := by linarith
    positivity
  have bounded_field_representation_one : (1 : ℝ) ≤ |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ h_loc_13761]
  calc (1 : ℝ) ≤ |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| := bounded_field_representation_one
    _ ≤ (y : ℝ) ^ d * (d * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * |α - x / y|) :=
        specialization_error_of_rational_approx hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ExplicitBounds_1.PolynomialGrowthBounds
