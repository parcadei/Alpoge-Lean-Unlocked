module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.GaloisMeasure_9
open ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem weight_update_eq_add_indicator {F F' : PolynomialListBounds L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.preserves_product_and_polynomial)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.exists_multiple_of_eigenvalue_mem F' τ k μ = E.exists_multiple_of_eigenvalue_mem F τ k μ + if k = F τ j₁ then (E.real_slice j₁).indicator 1 μ else 0 := by
  subst hF
  unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
  have hsum : (∑ j ∈ Finset.range E.preserves_product_and_polynomial, if j = j₁ then
      (if k = F τ j₁ then (E.real_slice j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.real_slice j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases h_loc_15441 : j = j₁
  · subst h_loc_15441
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne h_loc_15441, if_neg h_loc_15441, add_zero]

theorem eigenvalue_condition_eq_of_extension {F F' : PolynomialListBounds L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.exists_multiple_of_eigenvalue_mem F' τ' = E.exists_multiple_of_eigenvalue_mem F τ' := by
  subst hF
  funext k μ
  unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
  rw [Function.update_of_ne h]

theorem eigenvalue_mem_successive_levels {F F' : PolynomialListBounds L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.preserves_product_and_polynomial)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.exists_multiple_of_eigenvalue_mem F τ k μ ≤ E.exists_multiple_of_eigenvalue_mem F' τ k μ ∧ E.exists_multiple_of_eigenvalue_mem F' τ (k + 1) μ ≤ E.exists_multiple_of_eigenvalue_mem F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [weight_update_eq_add_indicator E hj hF]
    exact le_self_add
  · subst hF
    unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases h_loc_15441 : j = j₁
    · subst h_loc_15441
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne h_loc_15441]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem weight_difference_support {F F' : PolynomialListBounds L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.preserves_product_and_polynomial)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.exists_multiple_of_eigenvalue_mem F' τ k μ : ℝ) - E.exists_multiple_of_eigenvalue_mem F τ k μ ≠ 0) :
    μ ∈ E.real_slice j₁ ∧ (E.exists_multiple_of_eigenvalue_mem F' τ k μ : ℝ) - E.exists_multiple_of_eigenvalue_mem F τ k μ = 1 := by
  rw [weight_update_eq_add_indicator E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.real_slice j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem real_slice_bounds {j : ℕ} {μ : ℝ} (h : μ ∈ E.real_slice j) :
    E.measure_scale_2 j ≤ μ ∧ μ ≤ E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold BlowupSequenceOpenCover.measure_scale_2
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have h_loc_6798 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right h_loc_6798 hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold BlowupSequenceOpenCover.measure_scale_2 BlowupSequenceOpenCover.arithmetic_measure_constant
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end ExtendedRiemannHypothesis_1.GaloisMeasure_9

end
