module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open MvPolynomial

namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

private theorem int_log_height_nonneg (x : ℤ) : 0 ≤ w_arith.derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

private theorem int_log_height_zero : w_arith.derivation_finset_prod 0 = 0 := by
  simp [w_arith.derivation_finset_prod]

private theorem int_log_height_sub_le (x y : ℤ) : w_arith.derivation_finset_prod (x - y) ≤ w_arith.derivation_finset_prod x + w_arith.derivation_finset_prod y + Real.log 2 := by
  unfold w_arith.derivation_finset_prod
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have wed_100 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have h_loc_16003 : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem coeff_rename_mul_monomial {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem total_degree_monomial_one_le {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem polynomial_transformation_criterion : witt_weight_filtration_membership := by
  unfold witt_weight_filtration_membership
  intro ι ι' e k k' Q J F a a' he h_le_6143 hF ha ha'
  unfold w_arith.has_negligible_height at hF ⊢
  obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := hF
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have blo_104 : 0 ≤ J := by linarith
  have h_loc_18716 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * w_arith.derivation_finset_prod c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [int_log_height_zero, mul_zero]
      exact blo_104
    · have h := hcoeff d
      push_cast at h
      exact h
  have h_le_2070 : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (total_degree_monomial_one_le b)
      _ ≤ k' := by omega
  refine ⟨⟨h_le_2070 a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := h_loc_18716 _ (coeff_rename_mul_monomial he F a m)
    have h2 := mul_nonneg h_ne_zero_368 (int_log_height_nonneg ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (h_le_2070 a ha) (h_le_2070 a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := h_loc_18716 _ (coeff_rename_mul_monomial he F a m)
    have h2 := h_loc_18716 _ (coeff_rename_mul_monomial he F a' m)
    have exh_100 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left exh_100 h_ne_zero_368
    have h4 := mul_le_mul_of_nonneg_left (int_log_height_sub_le ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) h_ne_zero_368
    nlinarith

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
