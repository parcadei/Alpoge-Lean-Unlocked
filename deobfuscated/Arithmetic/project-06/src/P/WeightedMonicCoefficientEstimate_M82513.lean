import P.PolynomialSizeNonneg_M85779

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D

variable {F : Type} [Field F] [NumberField F]

theorem weighted_monic_coefficient_estimate {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : WeightedMonicPolynomial a N G) (hHN : H.natDegree ≤ N) (h_loc_10253 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_loc_23519 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
  have h_measurable_43 : G.Monic := hG.monic
  have h_le_4422 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have number_field_polynomial_4 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hco_100 : ∀ k, bivariate_polynomial_height_1 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_height_le_exp_of_coeff_bound _ (hG.factor_coeff_total_degree_le k) (h_loc_23519 k)
  have h_loc_1738 : ∀ k, bivariate_polynomial_height_1 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_height_le_exp_of_coeff_bound _ (h_loc_10253 k) (hHL k)
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), bivariate_polynomial_height_1 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [h_arg_4920]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => polynomial_size_nonneg _)
  have h_loc_22652 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hco_100 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [h_arg_4920]
    linarith
  have hM : ∀ i j, bivariate_polynomial_height_1
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_43).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [h_arg_4920, ← h_le_4422]
    exact root_multiplication_entry_height_le G h_measurable_43 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' h_measurable_43).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_le_4422]
  have hP : ∀ i j, bivariate_polynomial_height_1
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_43).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (polynomial_height_mul_le _ _).trans (mul_le_mul (h_loc_1738 k) ?_ (polynomial_size_nonneg _) (by positivity))
    have h := matrix_pow_entry_height_le _ hB0 hM k i j
    rwa [hcard] at h
  have dif_105 : bivariate_polynomial_height_1 (bivariate_resultant_1 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := det_height_le_factorial_mul_pow _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := geometric_sum_bound N hs1 number_field_polynomial_4 hB0 h_loc_22652
  calc house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F) ≤ bivariate_polynomial_height_1 (bivariate_resultant_1 G H) := house_coeff_le_height_1 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := dif_105
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem weighted_monic_coefficient_estimate_1 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : WeightedMonicPolynomial a N G) (hHN : H.natDegree ≤ N) (h_loc_10253 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_loc_23519 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := weighted_monic_coefficient_estimate hL hG hHN h_loc_10253 h_loc_23519 hHL m
  rw [hQe] at h
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_7919 : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have h_loc_3705 : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have number_field_polynomial_4 : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have h_le_6454 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le h_loc_3705 number_field_polynomial_4
  have h_loc_9699 : (N : ℝ) ≤ Y := h_loc_7919.trans (le_mul_of_one_le_right (by linarith) number_field_polynomial_4)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ lie_103 h_loc_9699 N)
  have hbound : house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ h_le_6454) hbound
  have h_loc_2990 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end w_arith.AllDegreesForm_1
