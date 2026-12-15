import P.ExistsSubsetShiftOfNormLe_M14390

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace admissible_family_bound

variable {F : Type} [Field F] [NumberField F]

theorem admissible_family_exponent_bound {r : ℕ} (f : AdmissiblePolynomialFamily r) {m δ y u w h_loc_19584 h_arg_3065 : ℕ} (h_loc_15316 : AuxiliarySizeBounds f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (h_loc_19584 : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ h_arg_3065) (h_le_3960 : 1 ≤ h_arg_3065) (h_arg_10088 : 3 * δ ≤ h_arg_3065)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ h_loc_19584 + u = δ + w
      else w = u + m ∧ h_loc_19584 + f.k * y = δ + 1 + m) :
    f.WeightedOrderConstraints o (o 0 + o 1 - local_log_height f m δ y) ∧ ∑ s, o s ≤ 6 * (h_arg_3065 : ℝ) + 3 * (local_log_height f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, h_loc_17223, -, h_loc_20222⟩ := h_loc_15316
  unfold local_log_height
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at h_loc_20222 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at h_loc_20222 hE ⊢
    rw [hP] at h_loc_17223 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h_loc_1938 : (h_loc_19584 : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : h_loc_19584 ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast h_loc_17223
    have hle_121 : (h_loc_19584 : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have h_loc_3967 : (2 * u + m : ℝ) ≤ h_arg_3065 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * hle_121 - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl h_loc_1938 ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl h_loc_1938 ⊢
      linarith
  · simp only [hs, if_true] at h_loc_20222 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := h_loc_20222
    obtain ⟨hw1, exists_norm_reduction, hE⟩ := hL
    have h_loc_3062 : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have h_loc_6067 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast exists_norm_reduction
    have hle_121 : (h_loc_19584 : ℝ) + u = δ + w := by exact_mod_cast hE
    have h_loc_3967 : (2 * u : ℝ) ≤ h_arg_3065 := by exact_mod_cast (by omega : 2 * u ≤ h_arg_3065)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * h_arg_3065 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * h_arg_3065)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * hle_121
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end admissible_family_bound

open admissible_family_bound in
theorem admissible_family_estimate : admissible_family_bound := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, h_lt_325, h_loc_21268, h_ne_zero_861, hrel, h_loc_15131, affine_product_remainder_le, exists_unit_intertwiner_2, coordinate_row_pairing, witt_pullback, valuation_cutoff_1, even_coordinate_form, fn, transformed_component, h_loc_11950⟩ :=
    trivial_reduction_bound hR hT hL hP hB hf hS
  obtain ⟨hlo_200, h_ne_89, h_le_4103, h_arg_6819, hsum⟩ := pair_height_valuation_bounds hB f.valuation_comparison_of_linear_forms
  have hθ := threshold_nonneg hB
  have hw : f.weighted_norm_mul_le = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) f.exists_level_three_translate = ![a, b, a + b] f.valuation_comparison_of_linear_forms := by
    unfold AdmissiblePolynomialFamily.exists_level_three_translate; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [combined_theta_values]
  have hsnd : aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.valuation_comparison_of_linear_forms := by
    unfold AdmissiblePolynomialFamily.snd; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [combined_theta_values]
  have h_loc_24867 : ∀ i, aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) (f.thr_101 i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [AdmissiblePolynomialFamily.thr_101, combined_theta_values]
  have hunit : aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) f.exists_adjoin_coeffs_of_valuation_cover = 1 := by
    unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover; split_ifs <;> simp [h_loc_24867]
  have htop : aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold AdmissiblePolynomialFamily.top; rw [h_loc_21268]; split_ifs <;> simp [h_loc_24867, hfst, hsnd]
  have complex_function_pairing : ∀ s, aeval (combined_theta_values a b ![π ^ f.e, E, n, 1, A]) (f.gram_form_eq_quadratic_of_sum s) =
      ![![a, b, a + b] f.valuation_comparison_of_linear_forms, ![b, a, a] f.valuation_comparison_of_linear_forms, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum, hfst, hsnd, htop, h_loc_24867]
  have sY : lie_hom_of_commutator (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc lie_hom_of_commutator (π ^ f.e) ≤ f.e * lie_hom_of_commutator π := height_pow_le_mul _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨valuation_cutoff_1, sY⟩
    · exact ⟨even_coordinate_form, affine_product_remainder_le⟩
    · exact ⟨fn, exists_unit_intertwiner_2⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [translated_modular_norm_one] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨transformed_component, by simpa using coordinate_row_pairing⟩
  · simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, map_sub, map_pow, map_mul, h_loc_24867, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [complex_function_pairing]
    fin_cases s
    · exact ⟨hlo_200, by simpa [AdmissiblePolynomialFamily.coordinate_growth_bound] using h_le_4103⟩
    · exact ⟨h_ne_89, by simpa [AdmissiblePolynomialFamily.coordinate_growth_bound] using h_arg_6819⟩
    · exact ⟨h_lt_325, by simpa [AdmissiblePolynomialFamily.coordinate_growth_bound] using witt_pullback⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [AdmissiblePolynomialFamily.coordinate_growth_bound, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [AdmissiblePolynomialFamily.coordinate_growth_bound, hw]
      simpa using affine_product_remainder_le
    · refine ⟨hn, ?_⟩
      simp only [AdmissiblePolynomialFamily.coordinate_growth_bound, hw]
      simpa using exists_unit_intertwiner_2
  · intro v wed_100
    obtain ⟨h_arg_7707, hm, h_loc_15316⟩ := hS v wed_100
    obtain ⟨uniformizer_valuation_lt_one, h_loc_21909, h_loc_24748⟩ := h_loc_11950 v wed_100
    have hpo : local_height_term_2 f a b ![π ^ f.e, E, n, 1, A] v =
        ![((valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + m v : ℕ) : ℝ), (valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) : ℝ), (valuation_pow_degree_le_of_total_degree_le v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (valuation_pow_degree_le_of_total_degree_le v E : ℝ), ((finite_place_norm_1 v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold local_height_term_2
      rw [complex_function_pairing]
      fin_cases s <;> simp [hm, valuation_exponent_pow v hπ, uniformizer_valuation_lt_one, h_loc_21909]
    have h_loc_10957 : valuation_pow_degree_le_of_total_degree_le v n + valuation_pow_degree_le_of_total_degree_le v L = f.k * valuation_pow_degree_le_of_total_degree_le v π + (valuation_pow_degree_le_of_total_degree_le v E + valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms)) := by
      have := congrArg (valuation_pow_degree_le_of_total_degree_le v) hrel
      rwa [valuation_exponent_mul v hn h_lt_325, valuation_exponent_mul v (pow_ne_zero _ hπ) (mul_ne_zero hE h_ne_89), valuation_exponent_pow v hπ,
        valuation_exponent_mul v hE h_ne_89] at this
    have h_le_3960 : 1 ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := (mem_ideal_pow_iff_le_valuation v hB.eq.2 1).1 (by rwa [pow_one])
    refine admissible_family_exponent_bound f h_loc_15316 _ hpo ?_ h_le_3960 (finite_norm_le_valuation_product hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, h_loc_20222⟩ := h_loc_15316
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at h_loc_21268 h_loc_20222 ⊢
        subst h_loc_21268
        rw [hm, uniformizer_valuation_lt_one, h_loc_21909] at h_loc_10957
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at h_loc_10957 ⊢
        omega
      · simp only [hs, if_true] at h_loc_20222 ⊢
        obtain ⟨-, -, hk, hy⟩ := h_loc_20222
        rw [uniformizer_valuation_lt_one, h_loc_21909, hk, hy] at h_loc_10957
        obtain ⟨h1, h2⟩ := h_loc_24748 hs
        exact ⟨h1, h2, by omega⟩

end w_arith.Flat.LieFactorIsomorphism
