module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
open NumberField w_arith.V

private theorem almost_all_places_eq_one {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra eva_108
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi eva_108))

open Classical in
private theorem finite_support_log_difference {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := almost_all_places_eq_one j
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := almost_all_places_eq_one fun p : B × κ => u p.1 p.2
  refine (adjoint_translation_formula ∪ AdjointGeneratingTriple).finite_toSet.subset fun w hw => ?_
  by_contra h_mem_1890
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h_mem_1890
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => combined_bound_eq w h_mem_1890.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [polynomial_relation_iff w h_mem_1890.1 _ hj, Real.log_one]

open Classical in
theorem com_105 {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (local_bracket_compatibility : InfinitePlace F → ℝ) (padic_matrix_set_transform : FinitePlace F → ℝ) (h_le_5319 : (Function.support padic_matrix_set_transform).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ local_bracket_compatibility v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      padic_matrix_set_transform w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    adelic_height j u a b ≤ adelic_height j' u' a' b' + ∑ v, (v.mult : ℝ) * local_bracket_compatibility v + ∑ᶠ w, padic_matrix_set_transform w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := finite_support_log_difference j u b hu
  have hg := finite_support_log_difference j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have h_le_2524 : (Function.support fun w : FinitePlace F => padic_matrix_set_transform w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (h_le_5319.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((h_le_2524.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib h_le_2524 hPs, finsum_add_distrib h_le_5319 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * local_bracket_compatibility v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold adelic_height
  linarith

end Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
