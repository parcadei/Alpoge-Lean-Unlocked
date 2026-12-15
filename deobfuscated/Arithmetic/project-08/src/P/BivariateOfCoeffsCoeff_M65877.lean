module

public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def exponent_of_pair {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma exponent_vector_injective (D : ℕ) :
    Function.Injective (exponent_of_pair (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [exponent_of_pair] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [exponent_of_pair] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma bivariate_of_coeffs_coeff (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (bivariate_of_coeffs D b).coeff m = ∑ k, if exponent_of_pair k = m then b k else 0 := by
  unfold bivariate_of_coeffs
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [exponent_of_pair]
  congr 1
  exact mul_one _

private lemma coeff_bivariate_of_coeffs (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (bivariate_of_coeffs D b).coeff (exponent_of_pair k) = b k := by
  rw [bivariate_of_coeffs_coeff, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(exponent_vector_injective D).ne hk']
  · simp

private lemma coeff_bivariate_eq_zero (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), exponent_of_pair k ≠ m) :
    (bivariate_of_coeffs D b).coeff m = 0 := by
  rw [bivariate_of_coeffs_coeff]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma degree_of_bivariate_of_coeffs_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (bivariate_of_coeffs D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), exponent_of_pair k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [exponent_of_pair] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [exponent_of_pair] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (coeff_bivariate_eq_zero D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma bivariate_coefficient_bound (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    bivariate_height_bound_1 H (bivariate_of_coeffs D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), exponent_of_pair k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, coeff_bivariate_of_coeffs D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using coeff_bivariate_eq_zero D _ m h, by simpa using hH⟩

private lemma auxiliary_power_bound_1 (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
    (ha : a ≤ (p : ℝ) ^ (10 * 10 ^ 9)) :
    (((10 ^ 10 : ℕ) : ℝ) * max 1 a) ^ (((4 * 10 ^ 9 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) - (4 * 10 ^ 9 : ℕ)))
      ≤ (p : ℝ) ^ 10 ^ 11 := by
  rw [show ((10 ^ 10 : ℕ) : ℝ) = 10 ^ 10 by norm_num,
    show ((4 * 10 ^ 9 : ℕ) : ℝ) = 4 * 10 ^ 9 by norm_num]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : max 1 a ≤ (p : ℝ) ^ (10 * 10 ^ 9) := max_le (one_le_pow₀ hp1) ha
  have hx : (1 : ℝ) ≤ 10 ^ 10 * max 1 a := by
    have := le_max_left (1 : ℝ) a
    nlinarith
  calc ((10 ^ 10 : ℝ) * max 1 a) ^ ((4 * 10 ^ 9 : ℝ) / (10 ^ 10 - 4 * 10 ^ 9))
      ≤ ((10 ^ 10 : ℝ) * max 1 a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = 10 ^ 10 * max 1 a := Real.rpow_one _
    _ ≤ (p : ℝ) ^ 34 * (p : ℝ) ^ (10 * 10 ^ 9) := by
        have neg_three_quarters_lt_im : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul neg_three_quarters_lt_im hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem multivariate_polynomial_identity_4 : number_field_order_condition := by
  intro h_loc_16179 h_loc_7251 h_loc_21243 p hp h_arg_2453
  obtain ⟨A, hA, exists_det_difference_representation⟩ := h_loc_21243 h_loc_16179 h_loc_7251 p 99999 (10 ^ 9) hp h_arg_2453 (by norm_num) (by norm_num)
  have h_loc_7147 : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have h_le_910 : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, exc_101, htA, height_comparison_of_auxiliary_hypotheses⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [h_loc_7147, h_le_910]; norm_num)
      (by rw [h_loc_7147]; norm_num)
  rw [h_loc_7147, h_le_910] at height_comparison_of_auxiliary_hypotheses
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (height_comparison_of_auxiliary_hypotheses.trans ?_)
    exact auxiliary_power_bound_1 p hp.two_le _ hAn
  refine ⟨bivariate_of_coeffs 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    bivariate_coefficient_bound 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact exc_101 (funext h)
    intro h
    have := coeff_bivariate_of_coeffs 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (degree_of_bivariate_of_coeffs_le 99999 _ i) (by norm_num)
  · refine (exists_det_difference_representation _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end Corollaries_1
