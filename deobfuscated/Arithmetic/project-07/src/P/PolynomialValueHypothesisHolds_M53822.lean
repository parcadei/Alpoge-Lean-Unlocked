module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial

namespace MvPolynomialUnivariate_1

noncomputable def binary_polynomial_automorphism : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem coordinate_action_eq_swap : energy_gap_le_perturbed_norm_sq binary_polynomial_automorphism = Prod.swap := by
  funext z
  simp [energy_gap_le_perturbed_norm_sq, binary_polynomial_automorphism, ev]
  rfl

theorem total_degree_rename_swap (f : BinaryPolynomial_1) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem degree_of_zero_rename_swap (f : BinaryPolynomial_1) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem filtered_model_lift_mono {f : BinaryPolynomial_1} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : rooted_direction_relation f T → rooted_direction_relation f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem not_filtered_model_lift_of_approximation (hEven : polynomial_value_condition_6) {f : BinaryPolynomial_1} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : NonvanishingThetaIndex f lam μ) (homogeneous_pred : 0 < lam) (ha : 0 < a) (hk : encard_ge_of_short_vector f lam μ a = 1)
    (hS : uniform_number_field_property_2 (rational_approximation_region lam a) (· ⊆ S)) : ¬ rooted_direction_relation f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf homogeneous_pred ha hκ hc (filtered_model_lift_mono hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem dyadic_condition_of_swap (hT : matrix_family_continuity_condition) {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)}
    (h : dyadic_derivation_condition (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : dyadic_derivation_condition f S := by
  have hp := coordinate_action_eq_swap
  have h' := (hT binary_polynomial_automorphism f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem binary_value_condition_swap (hT : matrix_family_continuity_condition) {f : BinaryPolynomial_1} {T : Set (ℚ × ℚ)}
    (h : binary_value_condition_1 (rename (Equiv.swap (0 : Fin 2) 1) f) T) : binary_value_condition_1 f (Prod.swap ⁻¹' T) := by
  have hp := coordinate_action_eq_swap
  have h' := (hT binary_polynomial_automorphism f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem integral_slope_approximation (h_loc_2468 : polynomial_values_finiteness) {f : BinaryPolynomial_1} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : NonvanishingThetaIndex f n μ) (hn : (0 : ℚ) < n) (hS : uniform_number_field_property_2 (rational_approximation_region n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (homogeneous_pred : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : BinaryPolynomial_1, NonvanishingThetaIndex g n μ → (divided_difference_bound g n μ).natTrailingDegree = encard_ge_of_short_vector f n μ r → binary_polynomial_condition_at g n) :
    uniform_number_field_property_2 (rational_approximation_region n (r : ℝ)) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine h_loc_2468 f n μ r S hf hn1 hS h3 ?_ IH
  rcases homogeneous_pred with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem reciprocal_slope_approximation (h_loc_2020 : homogeneous_polynomial_values_condition) (hT : matrix_family_continuity_condition) (h_loc_2468 : polynomial_values_finiteness) (hSM : polynomial_value_uniformity)
    (hST : reciprocal_exponent_swap_condition) (hRS : polynomial_values_conjecture) {f : BinaryPolynomial_1} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : NonvanishingThetaIndex f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ encard_ge_of_short_vector f (1 / q) μ a) (hS : uniform_number_field_property_2 (rational_approximation_region (1 / q) a) (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : BinaryPolynomial_1) (n : ℕ) (ν : ℚ), NonvanishingThetaIndex g n ν → 1 ≤ n →
      (divided_difference_bound g n ν).natTrailingDegree = encard_ge_of_short_vector f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ encard_ge_of_short_vector f (1 / q) μ a < (divided_difference_bound f (1 / q) μ).natDegree) → binary_polynomial_condition_at g n) :
    uniform_number_field_property_2 (rational_approximation_region (1 / q) a) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S := by
  have tan_101 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have homogeneous_pred : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have scaled_root_bound : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have h_loc_24420 : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← scaled_root_bound]; positivity
  have hlo_120 : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← scaled_root_bound, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨h_mem_1482, h_loc_7779⟩ := hSM f (1 / q) μ a hf homogeneous_pred ha
  rw [hinv] at h_mem_1482 h_loc_7779
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, scaled_root_bound] at h_loc_7779
  have hlt : encard_ge_of_short_vector f (1 / q) μ a < (divided_difference_bound f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc encard_ge_of_short_vector f (1 / q) μ a < 2 * encard_ge_of_short_vector f (1 / q) μ a := by omega
      _ ≤ q * encard_ge_of_short_vector f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : uniform_number_field_property_2 (rational_approximation_region q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', h_loc_2927⟩ := hST q _ κ c tan_101 h_loc_24420 hκ
    rw [hlo_120] at h_loc_2927
    exact ⟨κ', c', hκ', hc', h_loc_2927.trans (Set.preimage_mono hsub)⟩
  have h_loc_24669 : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [total_degree_rename_swap]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [degree_of_zero_rename_swap]; exact h2
  rcases h_loc_2468 _ q _ r⁻¹ (Prod.swap ⁻¹' S) h_mem_1482 (by omega) hS' h_loc_24669 (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans h_loc_7779) (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, commuting_matrix_polynomial_relation⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c homogeneous_pred ha hκ
    rw [hinv, parabolic_lie_automorphism_exp_of_nilpotent_ad, scaled_root_bound] at hsub
    exact ⟨κ', c', hκ', hc', (h_loc_2020 f).1 _ _ hsub (binary_value_condition_swap hT commuting_matrix_polynomial_relation)⟩
  · exact Or.inr (dyadic_condition_of_swap hT h)

end MvPolynomialUnivariate_1

open MvPolynomialUnivariate_1 in
theorem polynomial_value_hypothesis_holds : polynomial_value_hypothesis := by
  intro h_loc_2020 hT hEven h_arg_342 h_loc_2468 hSM hST hRS f lam μ a S hf homogeneous_pred ha hk hS h3 h2 h_le_5226 IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr homogeneous_pred).le
      rw [← Int.cast_natCast, h2, h1]
    exact integral_slope_approximation h_loc_2468 hf homogeneous_pred hS h3 h_le_5226
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp homogeneous_pred) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have rat_norm_inv_two_le_one : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at rat_norm_inv_two_le_one hr hlq
    subst hlq
    exact reciprocal_slope_approximation h_loc_2020 hT h_loc_2468 hSM hST hRS rat_norm_inv_two_le_one hr hf ha hk hS h3 h2 IH
  rcases h_arg_342 f lam μ a hf homogeneous_pred ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, not_filtered_model_lift_of_approximation hEven hf homogeneous_pred ha h1 hS⟩))

end w_arith.Deduction_1.BinaryValues_1
