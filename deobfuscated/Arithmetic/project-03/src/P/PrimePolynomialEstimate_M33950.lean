module
public import P.DyadicScaleBounds_M53251

@[expose] public section

namespace w_arith.Roth_1.NaturalScalarFamilyCondition

private theorem eq_zero_of_comp_affine_eq_zero {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra eva_108
  have exists_weighted_homogeneous_monic_relation : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have coefficient_linear_map_3 : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, exists_weighted_homogeneous_monic_relation]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [exists_weighted_homogeneous_monic_relation]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, coefficient_linear_map_3] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr eva_108) (pow_ne_zero _ hu) hlc.symm

private theorem pow_dvd_of_mul_rel_prime {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem prime_polynomial_estimate_3 : auxiliary_transform_condition := by
  classical
  intro p _ a b r T h u v c Q hu h_loc_10636 h_arg_6420 hc j hj
  haveI : DecompositionMonoid (local_pair_relation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (local_pair_relation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (local_pair_relation p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, h_loc_22046, h_le_313⟩ := h_loc_10636
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : auxiliary_coefficient_polynomial p) = 0 := by
    apply eq_zero_of_comp_affine_eq_zero (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← h_le_313]
    ring
  have hj' := congrArg (fun P : auxiliary_coefficient_polynomial p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have height_ratio_le : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (h_loc_22046 j) _
    · exact dvd_zero _
  exact pow_dvd_of_mul_rel_prime (r - p * j) hs height_ratio_le

end w_arith.Roth_1.NaturalScalarFamilyCondition
