import Mathlib

noncomputable section

namespace ExplicitBounds_1

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def house_transform_le (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def jacobian_corrected_partial_derivation (G u : R[X][X]) : R[X][X] :=
  derivative G * house_transform_le u - house_transform_le G * derivative u

def bivariate_polynomial_transform_6 (G u : R[X][X]) : R[X][X] :=
  derivative G * jacobian_corrected_partial_derivation G u - u * jacobian_corrected_partial_derivation G (derivative G)

end CommRing

def bivariate_polynomial_triple_condition {K : Type} [Field K] (G u w : K[X][X]) : Prop := bivariate_polynomial_transform_6 G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem coeff_derivation (u : R[X][X]) (i : ℕ) :
    (house_transform_le u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [house_transform_le, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem house_transform_zero {K : Type} [Field K] : house_transform_le (0 : K[X][X]) = 0 := by
  simp [house_transform_le]

theorem house_transform_add {R : Type} [CommRing R] (P Q : R[X][X]) :
    house_transform_le (P + Q) = house_transform_le P + house_transform_le Q := by
  ext1 i
  simp [coeff_derivation]

section Field

variable {K : Type} [Field K]

theorem house_transform_mul (a b : K[X][X]) :
    house_transform_le (a * b) = house_transform_le a * b + a * house_transform_le b := by
  ext1 n
  simp [coeff_derivation, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem house_transform_constant_1 (q : K[X]) : house_transform_le (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [coeff_derivation, coeff_C, *]

theorem house_transform_constant (c : K) : house_transform_le (C (C c) : K[X][X]) = 0 := by
  rw [house_transform_constant_1, derivative_C, map_zero]

end Field

theorem house_transform_scalar_mul {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    house_transform_le (C (C c) * P) = C (C c) * house_transform_le P := by
  ext1 i
  simp [coeff_derivation, coeff_C_mul]

theorem nat_degree_house_transform_le {K : Type} [Field K] (Q : K[X][X]) :
    (house_transform_le Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_derivation, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem map_house_transform_1 {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (house_transform_le u).map (mapRingHom φ) = house_transform_le (u.map (mapRingHom φ)) := by
  ext1 i
  simp [coeff_derivation, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem house_transform_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    house_transform_le (∑ i ∈ s, f i) = ∑ i ∈ s, house_transform_le (f i) := by
  ext1 n
  simp [coeff_derivation, finsetSum_coeff]

theorem coordinate_derivation_add (a b : K[X][X]) :
    jacobian_corrected_partial_derivation G (a + b) = jacobian_corrected_partial_derivation G a + jacobian_corrected_partial_derivation G b := by
  simp only [jacobian_corrected_partial_derivation, house_transform_add, derivative_add]
  ring

theorem coordinate_derivation_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    jacobian_corrected_partial_derivation G (∑ i ∈ s, f i) = ∑ i ∈ s, jacobian_corrected_partial_derivation G (f i) := by
  simp only [jacobian_corrected_partial_derivation, house_transform_sum, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem coordinate_derivation_mul_1 (a b : K[X][X]) :
    jacobian_corrected_partial_derivation G (a * b) = jacobian_corrected_partial_derivation G a * b + a * jacobian_corrected_partial_derivation G b := by
  simp only [jacobian_corrected_partial_derivation, house_transform_mul, derivative_mul]
  ring

theorem coordinate_derivation_constant (q : K[X]) :
    jacobian_corrected_partial_derivation G (C q) = derivative G * C (derivative q) := by
  simp [jacobian_corrected_partial_derivation, house_transform_constant_1]

theorem coordinate_derivation_one : jacobian_corrected_partial_derivation G 1 = 0 := by
  simpa using coordinate_derivation_constant G 1

theorem coordinate_derivation_self : jacobian_corrected_partial_derivation G G = 0 := by
  rw [jacobian_corrected_partial_derivation, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem coordinate_derivation_const_mul (G u : K[X][X]) (c : K) :
    jacobian_corrected_partial_derivation G (C (C c) * u) = C (C c) * jacobian_corrected_partial_derivation G u := by
  simp only [jacobian_corrected_partial_derivation, house_transform_scalar_mul, derivative_C_mul]
  ring

theorem coordinate_derivation_map {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (jacobian_corrected_partial_derivation G u).map (mapRingHom f) =
      jacobian_corrected_partial_derivation (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [jacobian_corrected_partial_derivation, derivative_map, map_house_transform_1]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem bivariate_transform_add_2 (G P Q : R[X][X]) :
    bivariate_polynomial_transform_6 G (P + Q) = bivariate_polynomial_transform_6 G P + bivariate_polynomial_transform_6 G Q := by
  simp only [bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation, house_transform_add, derivative_add]
  ring

theorem bivariate_transform_constant_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    bivariate_polynomial_transform_6 G (C (C c) * P) = C (C c) * bivariate_polynomial_transform_6 G P := by
  simp only [bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation, house_transform_scalar_mul, derivative_C_mul]
  ring

theorem bivariate_transform_sum (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    bivariate_polynomial_transform_6 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * bivariate_polynomial_transform_6 G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation, house_transform_le]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, bivariate_transform_add_2, bivariate_transform_constant_mul, ih]

theorem bivariate_transform_derivative_eq_zero (G : R[X][X]) : bivariate_polynomial_transform_6 G (derivative G) = 0 := by
  rw [bivariate_polynomial_transform_6, mul_comm, sub_self]

theorem map_bivariate_transform_1 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (bivariate_polynomial_transform_6 G u).map (mapRingHom φ) =
      bivariate_polynomial_transform_6 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation, derivative_map, map_house_transform_1]

end CommRing

section Field

variable {K : Type} [Field K]

theorem derivation_relation_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : bivariate_polynomial_triple_condition G u w) :
    bivariate_polynomial_triple_condition (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold bivariate_polynomial_triple_condition at *
  rw [← map_bivariate_transform_1, h, Polynomial.map_mul]

theorem derivation_relation_of_product (G₁ G₂ : K[X][X]) :
    bivariate_polynomial_triple_condition (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * house_transform_le G₁ - house_transform_le G₂ * derivative G₁))) +
        derivative G₂ * jacobian_corrected_partial_derivation (G₁ * G₂) (derivative G₁) -
          derivative G₁ * jacobian_corrected_partial_derivation (G₁ * G₂) (derivative G₂)) := by
  simp only [bivariate_polynomial_triple_condition, bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation, derivative_mul, derivative_add,
    house_transform_mul, house_transform_add]
  ring

theorem derivative_ne_zero_of_monic {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end ExplicitBounds_1
