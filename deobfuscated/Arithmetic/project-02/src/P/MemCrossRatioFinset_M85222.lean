module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem mem_cross_ratio_finset (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (exists_compatible_local_transform : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ absolute_value_quadruples v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne exists_compatible_local_transform))
  refine ⟨exists_compatible_local_transform, ?_⟩
  rw [cross_ratio, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem finite_sum_absolute_value_estimate [DecidableEq ι] (ha : Function.Injective a) {infinite_place_bounds_1 κ : ℝ} (hκ : infinite_place_bounds_1 ≤ κ)
    (commuting_matrix_polynomial_relation : finite_subset_separation_condition v a infinite_place_bounds_1) (h_loc_16003 : ∀ x y : L, v y ≤ infinite_place_bounds_1 * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ infinite_place_bounds_1 * v (a l - a l₃)) →
      ∀ i ∈ T, SublatticeShiftAndTailConditions (absolute_value_quadruples v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact SublatticeShiftAndTailConditions.leaf i
  obtain ⟨A, h_le_675, hA, h_mem_380, hsplit⟩ := commuting_matrix_polynomial_relation T hc
  obtain ⟨A', h_arg_7053, h_arg_4785, ⟨j, h_loc_12670⟩, h_loc_4251⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ infinite_place_bounds_1 * v (a l - a l') := by
    by_cases h_loc_1265 : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 h_loc_1265, h_mem_380, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self h_le_675]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, h_le_675, h_loc_1265, hA, hsplit⟩
  have h_loc_10535 := h_arg_7053 h_loc_12670
  have h_loc_298 : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, h_arg_4785⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ infinite_place_bounds_1 * v (a z - a w)) :
      (x, y, z, w) ∈ absolute_value_quadruples v a κ :=
    mem_cross_ratio_finset ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine SublatticeShiftAndTailConditions.node h_arg_7053 h_arg_4785 h_loc_12670
    ⟨fun h => h_arg_4785 (h ▸ h_loc_12670), hi, h_loc_10535, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset h_arg_7053 ⟨j, h_loc_12670⟩) ?_ i h_loc_298)
    (ih _ ((Finset.ssubset_iff_of_subset h_arg_7053).2 ⟨i, hi, h_arg_4785⟩) ?_ j h_loc_12670)
  · exact mem (fun h => h_arg_4785 (h ▸ h_loc_12670)) (h_loc_4251 j h_loc_12670 i h_loc_298 l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j h_loc_10535 i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (h_loc_4251 l hl l' hl' j h_loc_10535 i hi)
  · have h_loc_4601 := h_arg_7053 hl
    refine mem_cross_ratio_finset ha (fun h => hl' (h ▸ h_loc_4601)) ?_
    have h := h_loc_16003 (a l' - a l) (a l - a i) (hT l h_loc_4601 i hi l h_loc_4601 l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_loc_4601 : l ∈ T
    · have h_mem_2519 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨h_loc_4601, h⟩)
      exact h_loc_4251 l h_mem_2519 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l h_loc_4601
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_loc_4601 : l ∈ T
    · rw [v.map_sub (a l)]
      exact h_loc_4251 l₃ h₃ l (Finset.mem_sdiff.2 ⟨h_loc_4601, hl⟩) l₁ (h_arg_7053 h₁) l₂ (h_arg_7053 h₂)
    · exact hT l₁ (h_arg_7053 h₁) l₂ (h_arg_7053 h₂) l₃ (h_arg_7053 h₃) l h_loc_4601

theorem finite_absolute_value_estimate_1 : bounded_sum_of_abs_add_bound := by
  intro ι _ _ L _ v a infinite_place_bounds_1 κ ha hκ commuting_matrix_polynomial_relation h_loc_16003 i
  exact finite_sum_absolute_value_estimate ha hκ commuting_matrix_polynomial_relation h_loc_16003 Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end w_arith.scalar_extension_condition_1.FramePoleData
