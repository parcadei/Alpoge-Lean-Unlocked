module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial

namespace SeparatingFormFamily

theorem coeff_derivative_inner (G : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio G).coeff n = derivative (G.coeff n) := by
  simp only [deriv_coordinate_ratio, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem deriv_coordinate_ratio_mul (p q : BinaryPolynomial_1) : deriv_coordinate_ratio (p * q) = deriv_coordinate_ratio p * q + p * deriv_coordinate_ratio q := by
  ext1 n
  simp only [coeff_derivative_inner, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem is_unit_of_sq_dvd_smooth {G h : BinaryPolynomial_1} (hs : Smooth_1 G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ deriv_coordinate_ratio (h * h * k) := by
    rw [mul_assoc, deriv_coordinate_ratio_mul, deriv_coordinate_ratio_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem monic_sub_const_and_degree (f : BinaryPolynomial_1) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem cube_ne_shift_ratio (f : BinaryPolynomial_1) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : Smooth_1 (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro wed_100
  obtain ⟨ha, hda⟩ := monic_sub_const_and_degree f a hm hd
  obtain ⟨hb, -⟩ := monic_sub_const_and_degree f b hm hd
  set EquivariantPeriodMap := f - C (C a)
  set minpoly_estimate := f - C (C b)
  have h_le_2568 : EquivariantPeriodMap ≠ 0 := ha.ne_zero
  have h_loc_1919 : minpoly_estimate ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit EquivariantPeriodMap := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua h_le_2568
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ minpoly_estimate := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [EquivariantPeriodMap, minpoly_estimate, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ EquivariantPeriodMap := fun h2 =>
    hi.not_isUnit (is_unit_of_sq_dvd_smooth hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial_1) v
  have form_nonneg_of_mem : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have h_ne_zero_1269 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).2 form_nonneg_of_mem
  have h_ne_zero_569 : ι minpoly_estimate ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).2 h_loc_1919
  have key : m ^ 3 * minpoly_estimate = EquivariantPeriodMap * n ^ 3 := by
    apply IsFractionRing.injective BinaryPolynomial_1 E
    have e : (algebraMap BinaryPolynomial_1 E m / algebraMap BinaryPolynomial_1 E n) ^ 3 * ι minpoly_estimate = ι EquivariantPeriodMap := by
      rw [wed_100, div_mul_cancel₀ _ h_ne_zero_569]
    simp only [ι] at e h_ne_zero_1269
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h_ne_zero_1269)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [h_le_2568, form_nonneg_of_mem] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp form_nonneg_of_mem).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end SeparatingFormFamily
end w_arith.Deduction_1.RationalValues_1
