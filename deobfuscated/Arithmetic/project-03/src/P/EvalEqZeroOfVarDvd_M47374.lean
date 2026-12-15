module
public import P.HomogenizeIntegerPolynomial_M61493
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace w_arith.Roth_1
open MvPolynomial

theorem homogenize_top_coeff {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_integer_polynomial_1 d f)) = (f.coeff d : ℚ) := by
  rw [map_homogenize_int_eq_sum, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi local_valuation_transfer_of_variable_family
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) local_valuation_transfer_of_variable_family
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem homogenize_constant_coeff (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_integer_polynomial_1 d f)) = (f.coeff 0 : ℚ) := by
  rw [map_homogenize_int_eq_sum, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ mul_vec_mem_kernel
    simp [zero_pow mul_vec_mem_kernel]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem eval_eq_zero_of_var_dvd {i : Fin 2} {v : Fin 2 → ℚ} (wed_100 : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [wed_100]

theorem constant_coeff_ne_zero_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (has_deriv_at_linear_mul_difference : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have exists_weighted_homogeneous_monic_relation := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree eq_zero_of_rat_mul_integral, hd] at exists_weighted_homogeneous_monic_relation
  have h1 : d = 1 := by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm
  omega

theorem integer_polynomial_estimate : homogenization_condition := by
  intro d f hd has_deriv_at_linear_mul_difference hirr
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr eq_zero_of_rat_mul_integral
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast constant_coeff_ne_zero_of_irreducible hd has_deriv_at_linear_mul_difference hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((homogenize_int_is_homogeneous hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (homogenize_integer_polynomial_1 d f) with hG
    have is_unit_of_matrix_base_change : MvPolynomial.map (Int.castRingHom ℚ) (homogenize_integer_polynomial d f) = G * X 0 * X 1 := by
      simp [homogenize_integer_polynomial, hG]
    rw [is_unit_of_matrix_base_change]
    have h_loc_24386 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hne_106 : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := eval_eq_zero_of_var_dvd (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, homogenize_constant_coeff] at this
      exact hc0 this
    have continuous_matrix_eq : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := eval_eq_zero_of_var_dvd (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, homogenize_top_coeff hd.le] at this
        exact hlead this
      · have := eval_eq_zero_of_var_dvd (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have h_loc_23294 : Squarefree G := squarefree_map_homogenize_int hd hirr
    have h_le_4414 : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(h_loc_24386.irreducible.isRelPrime_iff_not_dvd.mpr hne_106).symm, h_loc_23294, h_loc_24386.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr continuous_matrix_eq).symm, h_le_4414, hX1.squarefree⟩
  · have h := norm_homogenize d f
    unfold CompatibleTorsionAction at h ⊢
    unfold homogenize_integer_polynomial
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end w_arith.Roth_1
