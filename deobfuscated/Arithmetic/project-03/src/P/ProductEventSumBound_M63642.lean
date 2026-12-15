module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteRealSum
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem product_event_sum_bound (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) (i : Ω₁ → ℝ)
    (j : Ω₂ → ℝ) (hi : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω) (hj : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω)
    (E : Ω₁ × Ω₂ → Prop) :
    ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size E) * ((μ₁.adic_integral i + μ₂.adic_integral j) / 2) := by
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have embed_doubled_index : μ₁.adic_integral i = ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 := by
    unfold AdicLiftingConditions.adic_integral
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₁ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hi ω hω h)]
  have period_pairing_sequence : μ₂.adic_integral j = ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 := by
    unfold AdicLiftingConditions.adic_integral
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₂ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hj ω hω h)]
  have hA : 0 ≤ ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₁ ω) (le_max_right _ _)
  have hB : 0 ≤ ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₂ ω) (le_max_right _ _)
  have h_loc_5629 : ∀ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt (if E ω then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
    intro ω hω
    obtain ⟨m1, dot_product_singleton_words⟩ := Finset.mem_product.mp hω
    have h_loc_7621 : (μ₁.witt_filtration_finset_prod μ₂).w ω = μ₁.w ω.1 * μ₂.w ω.2 := rfl
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte]
      rcases (hw₁ ω.1).eq_or_lt with h1 | h1
      · rw [h_loc_7621, ← h1]; simp
      rcases (hw₂ ω.2).eq_or_lt with h2 | h2
      · rw [h_loc_7621, ← h2]; simp
      have i0 := hi _ m1 h1
      have eventually_eq_of_equal_invariants := hj _ dot_product_singleton_words h2
      rw [max_eq_left i0, max_eq_left eventually_eq_of_equal_invariants, h_loc_7621, ← Real.sqrt_mul (mul_pos h1 h2).le]
      have stable_subspace_of_commuting_span : min (i ω.1) (j ω.2) ^ 2 ≤ i ω.1 * j ω.2 := by
        rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min i0 eventually_eq_of_equal_invariants) i0
      have hsq : (μ₁.w ω.1 * μ₂.w ω.2 * min (i ω.1) (j ω.2)) ^ 2 ≤
          μ₁.w ω.1 * μ₂.w ω.2 * (μ₁.w ω.1 * i ω.1 * (μ₂.w ω.2 * j ω.2)) := by
        calc _ = (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * min (i ω.1) (j ω.2) ^ 2 := by ring
          _ ≤ (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * (i ω.1 * j ω.2) := by gcongr
          _ = _ := by ring
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    · simp [hE]
  have hAB : Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) * ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) ≤
      ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 := by
    rw [show ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 =
      Real.sqrt ((((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2) ^ 2)
      from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) -
      ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0)])
  calc _ ≤ ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, Real.sqrt (if E ω then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := Finset.sum_le_sum h_loc_5629
    _ ≤ Real.sqrt (∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, if E ω then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0) *
        Real.sqrt (∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
        refine Real.sum_sqrt_mul_sqrt_le _ (fun ω => ?_) (fun ω => ?_)
        · split_ifs
          · exact mul_nonneg (hw₁ _) (hw₂ _)
          · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hw₁ _) (le_max_right _ _)) (mul_nonneg (hw₂ _) (le_max_right _ _))
    _ = Real.sqrt ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size E) * Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) *
        ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) := by
        congr 2
        · rw [AdicLiftingConditions.analytic_component_size, Finset.sum_filter]
        · show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, _ = _
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        rw [embed_doubled_index, period_pairing_sequence]
        exact mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg _)

end Corollaries_1.SumProduct_1.FiniteRealSum
