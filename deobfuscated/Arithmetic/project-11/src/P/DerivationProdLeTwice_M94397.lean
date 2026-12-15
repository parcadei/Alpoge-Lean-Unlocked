import P.Core_M46214

open MvPolynomial

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

private lemma derivation_prod_le_twice {x : ℤ} (hx : |x| ≤ 3) : w_arith.derivation_finset_prod x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold w_arith.derivation_finset_prod
  linarith

private lemma negligible_height_of_coeff_bound {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : has_negligible_height k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (derivation_prod_le_twice (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma abs_coeff_variable_le_one {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma gram_coeff_abs_le_two (r : ℕ) (v : Fin 3)
    (a : bid_100 r →₀ ℕ) : |(gram_form_eq_quadratic_of_sum r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (abs_coeff_variable_le_one _ a).trans (by norm_num)
  · exact (abs_coeff_variable_le_one _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (bid_100 r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (bid_100 r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (bid_100 r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (bid_100 r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [abs_coeff_variable_le_one (Sum.inl 0 : bid_100 r) a,
                                       abs_coeff_variable_le_one (Sum.inl 1 : bid_100 r) a])

private lemma gram_total_degree_le_one (r : ℕ) (v : Fin 3) : (gram_form_eq_quadratic_of_sum r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [gram_form_eq_quadratic_of_sum, totalDegree_X]
  · simp [gram_form_eq_quadratic_of_sum, totalDegree_X]
  · simp only [gram_form_eq_quadratic_of_sum, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma exists_interpolation_monomial (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (bid_100 r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (bid_100 r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma interpolation_total_degree_le (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (bid_100 r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (bid_100 r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem polynomial_coefficient_condition_holds_7 : negligible_height_estimates := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have val_151 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => negligible_height_of_coeff_bound hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((gram_total_degree_le_one r v).trans val_151) ?_)
    exact (interpolation_total_degree_le r v).trans hk
  · obtain ⟨s, hs⟩ := exists_interpolation_monomial r v
    classical
    rw [rational_shadow_estimate, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := gram_coeff_abs_le_two r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact negligible_height_of_coeff_bound hQ' (by simpa [exists_alg_closed_valuation_extension, totalDegree_X] using val_151)
        fun a => (abs_coeff_variable_le_one _ a).trans (by norm_num)
    · exact negligible_height_of_coeff_bound hQ' (by simp [exists_alg_closed_valuation_extension]) fun a => by
        classical
        simp only [exists_alg_closed_valuation_extension, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact negligible_height_of_coeff_bound hQ' (by simp [exists_alg_closed_valuation_extension]) fun a => by
        classical
        simp only [exists_alg_closed_valuation_extension, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact negligible_height_of_coeff_bound hQ' ((gram_total_degree_le_one r _).trans val_151)
        fun a => (gram_coeff_abs_le_two r _ a).trans (by norm_num)

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
