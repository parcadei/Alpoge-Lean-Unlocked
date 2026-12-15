module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial

namespace Isn_100

theorem coeff_derivative_inner (G : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio G).coeff n = derivative (G.coeff n) := by
  unfold deriv_coordinate_ratio
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, derivative_zero]

theorem deriv_coordinate_ratio_mul (a b : BinaryPolynomial_1) : deriv_coordinate_ratio (a * b) = deriv_coordinate_ratio a * b + a * deriv_coordinate_ratio b := by
  ext1 n
  simp only [coeff_derivative_inner, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem is_unit_of_sq_dvd_smooth {G H : BinaryPolynomial_1} (hG : Smooth_1 G) (hH : H * H ∣ G) : IsUnit H := by
  obtain ⟨p, q, r, h⟩ := hG
  obtain ⟨M, rfl⟩ := hH
  refine isUnit_of_dvd_one ?_
  rw [← h, deriv_coordinate_ratio_mul, deriv_coordinate_ratio_mul, derivative_mul, derivative_mul]
  exact ⟨p * (deriv_coordinate_ratio H * M + deriv_coordinate_ratio H * M + H * deriv_coordinate_ratio M) + q * (derivative H * M + derivative H * M +
    H * derivative M) + r * H * M, by ring⟩

theorem degree_of_leading_coeff {G : BinaryPolynomial_1} (hm : G.Monic) (hG : Smooth_1 G) :
    Squarefree (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) := by
  intro h hh
  have h0 : h ≠ 0 := by
    rintro rfl
    exact (hm.map _).ne_zero (zero_dvd_iff.1 (by simpa using hh))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℚ[X]) h0
  set H := (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) h).primPart
  have h_le_5420 : H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣ h := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) h
    have hu : IsUnit (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b)) :=
      isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] _)).2
        (nonZeroDivisors.ne_zero hb)))
    rw [← hu.dvd_mul_left, ← smul_eq_C_mul, algebraMap_smul, ← e,
      (IsLocalization.integerNormalization _ h).eq_C_content_mul_primPart, Polynomial.map_mul]
    exact dvd_mul_left _ _
  apply is_unit_of_sq_dvd_smooth hG
  refine ((isPrimitive_primPart _).mul
    (isPrimitive_primPart _)).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℚ[X]) ?_
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul h_le_5420 h_le_5420).trans hh

end Isn_100

theorem exists_integral_polynomial_simple_root : Isn_100 := by
  intro G hm hG
  have : CharZero (FractionRing ℚ[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  obtain ⟨a, b, e⟩ := PerfectField.separable_iff_squarefree.2 (Isn_100.degree_of_leading_coeff hm hG)
  obtain ⟨s, hs, complex_linear_part_basis⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) a
  obtain ⟨t, ht, antilinear_part_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) b
  refine ⟨s * t, C t * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [derivative_map] at e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, complex_linear_part_basis, antilinear_part_eq, map_mul]
  rw [← algebraMap_smul (FractionRing ℚ[X]) s a, ← algebraMap_smul (FractionRing ℚ[X]) t b,
    smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) s) *
    C (algebraMap ℚ[X] (FractionRing ℚ[X]) t)) * e

end w_arith.Deduction_1.RationalValues_1
