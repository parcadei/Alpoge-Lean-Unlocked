module
public import P.HomogeneousVanishingBound_M88718
public import P.IndicatorTransformAtSix_M83437

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace PolynomialCoefficients_14

theorem value_condition_mono {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : binary_polynomial_value_condition_1 f S') :
    binary_polynomial_value_condition_1 f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem binary_value_condition_union {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (hS : binary_polynomial_value_condition_1 f S) (hS' : binary_polynomial_value_condition_1 f S') :
    binary_polynomial_value_condition_1 f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end PolynomialCoefficients_14

open PolynomialCoefficients_14 in
theorem binary_value_support_condition_holds : binary_value_support_condition := by
  intro h_arg_13599 f lam μ htop homogeneous_pred
  obtain ⟨m₀, hm₀, hw₀, ht₀, stable_subspace_of_commuting_span⟩ := exists_minimal_weight_exponent htop
  have h_mem_1482 : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases h_mem_2233 : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, h_arg_10757, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := h_mem_2233
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, h_loc_13208, h_loc_2294⟩ := Finset.mem_filter.1 h_arg_10757
    set h_loc_24045 : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with h_arg_8149
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast h_loc_13208)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast h_loc_2294)
    have hpos : 0 < h_loc_24045 := div_pos hn hd
    have h_loc_15096 : h_loc_24045 * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : h_loc_24045 < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (h_mem_1482 m₁ hm₁) fun h => ?_
        have := stable_subspace_of_commuting_span m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [h_arg_8149, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_loc_24045 * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ h_loc_24045 :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have h_loc_21736 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt h_loc_24045 m < wt h_loc_24045 m₀ := by
      intro m hm h0
      have hw := h_mem_1482 m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have h_loc_13254 : NonvanishingThetaIndex f h_loc_24045 (wt h_loc_24045 m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := h_mem_1482 m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt h_loc_24045 m₁ = wt h_loc_24045 m₀ := by
      simp only [wt]
      linarith
    refine ⟨h_loc_24045, wt h_loc_24045 m₀, hpos, hlt, h_loc_13254, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra eva_108
        obtain ⟨m, hm, hw, h0⟩ := exists_support_weight_of_coeff_ne_zero eva_108
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_weighted_part hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [coeff_weighted_part hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := h_loc_13208
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := exists_positive_dominance_constants hm₀ h_mem_1482 hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := h_arg_13599 f h_loc_24045 (wt h_loc_24045 m₀) κ' C h_loc_13254 hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine value_condition_mono ?_ (binary_value_condition_union (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [GradedOperatorExpansion, binary_polynomial_rational_region, rational_approximation_region, indicator_transform_at_six, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨coordinate_height_bound_one, h_arg_14344, bounded_integral_weighted_coeff⟩, hnot⟩ := hz
      have h_lt_836 : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) bounded_integral_weighted_coeff
      by_cases hA : C * (z.2 : ℝ) ^ (h_loc_24045 : ℝ) ≤ z.1
      · exact Or.inl ⟨coordinate_height_bound_one, h_arg_14344, bounded_integral_weighted_coeff, hA⟩
      · refine Or.inr ⟨⟨coordinate_height_bound_one, (not_le.1 hA).le, h_lt_836⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨coordinate_height_bound_one, h2, bounded_integral_weighted_coeff⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, bounded_integral_weighted_coeff⟩)
  · left
    push Not at h_mem_2233
    obtain ⟨κ, C, hκ, hC, hdom⟩ := exists_positive_dominance_constants (h_loc_24045 := 0) hm₀ h_mem_1482 fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h_mem_2233 m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change binary_polynomial_value_condition_1 f (GradedOperatorExpansion lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine value_condition_mono ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [GradedOperatorExpansion, indicator_transform_at_six, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨coordinate_height_bound_one, h_arg_14344, bounded_integral_weighted_coeff⟩, h_analytic_18⟩ := hz
      refine ⟨coordinate_height_bound_one, h_arg_14344, bounded_integral_weighted_coeff, ?_⟩
      have h_loc_18646 : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast h_analytic_18
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact h_loc_18646.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end w_arith.Deduction_1.BinaryValues_1
