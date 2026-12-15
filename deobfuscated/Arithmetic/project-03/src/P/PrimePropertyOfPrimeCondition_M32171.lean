module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem pow_dvd_pderiv {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem prime_property_of_prime_condition (h_arg_6422 : polynomial_elimination_hypothesis_3) : weighted_form_condition := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, h_loc_20222, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (local_pair_relation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (local_pair_relation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (local_pair_relation p); exact inferInstance)
  have hL : ∀ f g : auxiliary_coefficient_polynomial p, auxiliary_polynomial_transform_3 p b (f * g) = auxiliary_polynomial_transform_3 p b f * g + f * auxiliary_polynomial_transform_3 p b g :=
    fun f g => (h_arg_6422 p a b 0 f g).2.2.1
  let is_double_indexing : auxiliary_coefficient_polynomial p →+ auxiliary_coefficient_polynomial p := AddMonoidHom.mk' (auxiliary_polynomial_transform_3 p b) (fun f g => (h_arg_6422 p a b 0 f g).2.2.2)
  have h_loc_10562 : ∀ x : local_pair_relation p, auxiliary_polynomial_transform_3 p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [auxiliary_polynomial_transform_3, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : auxiliary_polynomial_transform_3 p b 1 = 0 := by simpa using h_loc_10562 1
  have h_le_5760 : ∀ j : ℕ, auxiliary_polynomial_transform_3 p b (om ^ (j + 1)) = ((j : auxiliary_coefficient_polynomial p) + 1) * om ^ j * auxiliary_polynomial_transform_3 p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → local_pair_relation p := fun j => if j ≤ n then c j else 0 with h_arg_4609
  have uniform_point_valuation_bound : c0 (n + 1) = 0 := by simp [h_arg_4609]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [h_arg_4609, hj, if_true]; exact hc j
    · simp only [h_arg_4609, hj, if_false]; exact dvd_zero _
  have h_ne_zero_368 : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [h_arg_4609, this, if_true]
  have h_loc_10212 : auxiliary_polynomial_transform_3 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : auxiliary_coefficient_polynomial p) + 1) * om ^ j * auxiliary_polynomial_transform_3 p b om) := by
    change is_double_indexing _ = _
    rw [map_sum]
    simp only [is_double_indexing, AddMonoidHom.mk'_apply, hL, h_loc_10562]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, uniform_point_valuation_bound]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_le_5760]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : local_pair_relation p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, h_loc_20222.mul_left h_loc_20222, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply pow_dvd_pderiv
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : local_pair_relation p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : local_pair_relation p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * auxiliary_polynomial_transform_3 p b Q
        = Polynomial.C s * auxiliary_polynomial_transform_3 p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, h_loc_10562, map_mul]; ring
      _ = Polynomial.C s * auxiliary_polynomial_transform_3 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [h_ne_zero_368]
      _ = _ := by
          rw [h_loc_10212, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end w_arith.Roth_1.NaturalScalarFamilyCondition
