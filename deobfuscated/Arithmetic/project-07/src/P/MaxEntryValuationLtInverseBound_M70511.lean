module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace MvPolynomialFactorization

theorem rat_cast_nat_rpow (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1} {n : ℕ} {a s : ℚ}

theorem mem_scaled_approximation_region (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    energy_gap_le_perturbed_norm_sq σ w ∈ rational_approximation_region n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [rational_approximation_region, Set.mem_ofPred_eq, hσ, rat_cast_nat_rpow]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem mem_operator_expansion_iff (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ GradedOperatorExpansion n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [GradedOperatorExpansion, Set.mem_ofPred_eq, rat_cast_nat_rpow]

theorem energy_gap_zero_1 (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    energy_gap_le_perturbed_norm_sq σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem inverse_triangular_action (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    energy_gap_le_perturbed_norm_sq σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem coordinate_action_cast_pair (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem graded_region_subset_preimage (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : rational_approximation_region n a κ c ⊆ S) :
    GradedOperatorExpansion n (κ / r) c ⊆ energy_gap_le_perturbed_norm_sq σ ⁻¹' S := by
  intro w hw
  rw [mem_operator_expansion_iff] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((mem_scaled_approximation_region hσ κ c w).2 ⟨?_, h2⟩)
  have h_loc_23187 : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos h_loc_23187]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem admissible_scale_preimage_shear (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : rational_approximation_region n a κ c ⊆ S) : AdmissibleScale (energy_gap_le_perturbed_norm_sq σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((mem_scaled_approximation_region hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem polynomial_action_ext {σ₁ σ₂ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1} (h_loc_6297 : ∀ z, energy_gap_le_perturbed_norm_sq σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (h_lt_1193 : ∀ z, energy_gap_le_perturbed_norm_sq σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    rational_approximation_region n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      energy_gap_le_perturbed_norm_sq σ₁ '' GradedOperatorExpansion n κ₁ c₁ ∪ energy_gap_le_perturbed_norm_sq σ₂ '' GradedOperatorExpansion n κ₂ c₂ ∪ energy_gap_le_perturbed_norm_sq σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, energy_gap_le_perturbed_norm_sq τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ GradedOperatorExpansion n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← inverse_triangular_action hτ htne z, mem_scaled_approximation_region hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have h_loc_9725 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [mem_operator_expansion_iff]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) h_lt_1193 ?_, inverse_triangular_action h_lt_1193 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, inverse_triangular_action h_loc_6297 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) h_loc_6297 h,
      inverse_triangular_action h_loc_6297 hs z⟩)

theorem max_101 (hL : homogeneous_polynomial_values_condition) (hT : matrix_family_continuity_condition) {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : rational_approximation_region n a κ c ⊆ S)
    (h_loc_462 : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (exists_weighted_homogeneous_monic_relation : 3 ≤ f.totalDegree) (h_mem_2233 : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (h_le_521 : (σ f).degreeOf 0 = f.degreeOf 0) (h_le_3987 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : binary_polynomial_condition_at (σ f) n) :
    dyadic_derivation_condition f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq σ '' GradedOperatorExpansion n κ' c') ∧
      binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq σ '' {z | |z.1| ≤ 0}) := by
  have h0 := energy_gap_zero_1 hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ AdmissibleScale (energy_gap_le_perturbed_norm_sq σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(h_le_3987 rfl).symm ▸ exists_weighted_homogeneous_monic_relation, by norm_num⟩
    · exact Or.inr (admissible_scale_preimage_shear hσ (by omega) hκ hS)
  rcases hst (energy_gap_le_perturbed_norm_sq σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, graded_region_subset_preimage hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', commuting_matrix_polynomial_relation⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 h_loc_462 commuting_matrix_polynomial_relation,
      (hT σ f _ h0).2.2.2.2.2.2 h_loc_462 ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(h_le_3987 rfl).symm ▸ exists_weighted_homogeneous_monic_relation, by norm_num⟩
    · have := h_mem_2233.resolve_left hn1
      omega

end MvPolynomialFactorization

open MvPolynomialFactorization in
theorem polynomial_value_growth_bound_holds : polynomial_value_growth_bound := by
  intro hL hT hC f n μ a S hf hn h_loc_8242 exists_weighted_homogeneous_monic_relation h_mem_2233 h_arg_6004
  obtain ⟨κ, c, hκ, hc, hS⟩ := h_loc_8242
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, h_loc_6297, h_loc_18416, h_arg_13162, h_loc_10892, h_arg_14168⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, h_lt_1193, h_arg_5980, h_arg_7198, h_le_4438, h_arg_14173⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases max_101 hL hT h_loc_6297 hn hr rfl hκ hc hS (coordinate_action_cast_pair h_loc_6297 1 (by push_cast; field_simp))
      exists_weighted_homogeneous_monic_relation h_mem_2233 h_loc_10892 h_arg_14168 (h_arg_6004 _ h_loc_18416 h_arg_13162) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases max_101 hL hT h_lt_1193 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (coordinate_action_cast_pair h_lt_1193 (-1) (by push_cast; field_simp)) exists_weighted_homogeneous_monic_relation h_mem_2233 h_le_4438 h_arg_14173
      (h_arg_6004 _ h_arg_5980 h_arg_7198) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (polynomial_action_ext h_loc_6297 h_lt_1193 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end w_arith.Deduction_1.BinaryValues_1
