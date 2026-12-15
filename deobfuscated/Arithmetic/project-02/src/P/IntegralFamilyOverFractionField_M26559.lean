import P.IntegralFamilyOverFractionField_M72217

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.invariant_family_cardinality_condition

open Polynomial
open EquivariantVectorCovectorFamily.valuation_support_condition_holds (rational_valuation_subring is_unit_of_five_not_dvd is_coprime_of_linear_combination_unit)

local notation "𝐗" => Polynomial.X

theorem bezout_constant_is_unit : IsUnit (244109376 : rational_valuation_subring) := by
  simpa using is_unit_of_five_not_dvd 244109376 (by norm_num)

def A : rational_valuation_subring[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : rational_valuation_subring[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem derivative_octic_1 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic_a : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_octic_1 _

theorem derivative_octic_b : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := derivative_octic _

theorem auxiliary_degree_eq_eight : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem polynomial_a_monic : A.Monic := by
  simp only [A]
  monicity!

theorem reverse_a_eq_b : A.reverse = B := by
  rw [Polynomial.reverse, auxiliary_degree_eq_eight, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem bezout_octic_derivative : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [derivative_octic_a, A]
  ring

theorem octic_bezout_identity : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [derivative_octic_b, B]
  ring

theorem is_unit_valuation_polynomial_constant : IsUnit (244109376 : rational_valuation_subring[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr bezout_constant_is_unit

theorem polynomial_b_coprime_derivative : IsCoprime B (derivative B) := is_coprime_of_linear_combination_unit is_unit_valuation_polynomial_constant octic_bezout_identity

theorem map_parameter_polynomial : A.map rational_valuation_subring.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem mapped_polynomial_a_separable : (A.map rational_valuation_subring.subtype).Separable := by
  rw [Polynomial.Separable, map_parameter_polynomial]
  refine is_coprime_of_linear_combination_unit (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_octic_1]
  ring

theorem coeff_octic_eight : A.coeff 8 = 1 := by
  have := polynomial_a_monic
  rw [Monic, leadingCoeff, auxiliary_degree_eq_eight] at this
  exact this

theorem constant_coeff_eq_one_1 : B.coeff 0 = 1 := by
  rw [← reverse_a_eq_b, coeff_zero_reverse]
  exact polynomial_a_monic

theorem constant_coeff_eq : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem coeff_octic_one : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem variable_mem_neg_weight : (𝐗 : rational_valuation_subring[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := is_unit_valuation_polynomial_constant.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout_octic_derivative, ← mul_assoc, hw, one_mul]

theorem aeval_unramified_of_derivations_eq_zero : Algebra.FormallyUnramified rational_valuation_subring (rational_valuation_subring[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId rational_valuation_subring _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ variable_mem_neg_weight

theorem integral_family_over_fraction_field (k : Type) [Field k] [Algebra rational_valuation_subring k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) bezout_octic_derivative
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : rational_valuation_subring[X])) := is_unit_valuation_polynomial_constant.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end w_arith.ValuedFieldExtensions_5.invariant_family_cardinality_condition
