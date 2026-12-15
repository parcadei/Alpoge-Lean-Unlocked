import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace absolute_value_compatibility_of_height_condition

open IntermediateField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def lie_word_functional_of_index_bounds (s : Set K) : Subfield K where
  carrier := {c | ∃ A : Finset L, ∀ (k : Type) [Field k] [Algebra k L] [Algebra k K]
    [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) → c ∈ adjoin k s}
  mul_mem' := by
    classical
    rintro x y ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A ∪ B, ?_⟩
    intro k _ _ _ _ h
    exact mul_mem (hA k fun a ha => h a (Finset.mem_union_left _ ha))
      (hB k fun a ha => h a (Finset.mem_union_right _ ha))
  one_mem' := by
    refine ⟨∅, ?_⟩
    intro k _ _ _ _ _
    exact one_mem _
  add_mem' := by
    classical
    rintro x y ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A ∪ B, ?_⟩
    intro k _ _ _ _ h
    exact add_mem (hA k fun a ha => h a (Finset.mem_union_left _ ha))
      (hB k fun a ha => h a (Finset.mem_union_right _ ha))
  zero_mem' := by
    refine ⟨∅, ?_⟩
    intro k _ _ _ _ _
    exact zero_mem _
  neg_mem' := by
    rintro x ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro k _ _ _ _ h
    exact neg_mem (hA k h)
  inv_mem' := by
    rintro x ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro k _ _ _ _ h
    exact inv_mem (hA k h)

theorem pow_mul_mem_of_span_mul_le (s : Set K) (c : K) (hc : c ∈ adjoin L s) : c ∈ lie_word_functional_of_index_bounds (L := L) s := by
  have hle : (adjoin L s).toSubfield ≤ lie_word_functional_of_index_bounds (L := L) s := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro x (⟨l, rfl⟩ | hx)
    · refine ⟨{l}, ?_⟩
      intro k _ _ _ _ h
      obtain ⟨y, hy⟩ := h l (Finset.mem_singleton_self l)
      rw [← hy, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ y
    · refine ⟨∅, ?_⟩
      intro k _ _ _ _ _
      exact subset_adjoin k s hx
  exact hle hc

theorem adjoin_descent (s : Set K) (U : Finset K) : ∃ A : Finset L, ∀ (k : Type) [Field k] [Algebra k L]
    [Algebra k K] [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) →
      ∀ c ∈ U, c ∈ adjoin L s → c ∈ adjoin k s := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_⟩
    intro k _ _ _ _ _ c hc
    simp at hc
  | @insert c U hcU ih =>
    obtain ⟨A, hA⟩ := ih
    by_cases hc : c ∈ adjoin L s
    · obtain ⟨B, hB⟩ := pow_mul_mem_of_span_mul_le s c hc
      refine ⟨A ∪ B, ?_⟩
      intro k _ _ _ _ h x hx hxL
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hB k fun a ha => h a (Finset.mem_union_right _ ha)
      · exact hA k (fun a ha => h a (Finset.mem_union_left _ ha)) x hx hxL
    · refine ⟨A, ?_⟩
      intro k _ _ _ _ h x hx hxL
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd hxL hc
      · exact hA k h x hx hxL

end absolute_value_compatibility_of_height_condition

theorem absolute_value_compatibility_of_height_condition : absolute_value_valuation_compatibility_1 := by
  intro L K _ _ _ s T
  classical
  let M := IntermediateField.adjoin L s
  let h_loc_3205 : K → Finset K := fun a =>
    if h : IsAlgebraic M a then Finset.image (fun x : M => (x : K)) (Classical.choose h).coeffs
    else ∅
  obtain ⟨A, hA⟩ := absolute_value_compatibility_of_height_condition.adjoin_descent (L := L) s (T ∪ T.biUnion h_loc_3205)
  refine ⟨A, ?_⟩
  intro k _ _ _ _ h a ha
  refine ⟨fun h_ne_zero_72 => hA k h a (Finset.mem_union_left _ ha) h_ne_zero_72, fun halg => ?_⟩
  have hspec := Classical.choose_spec halg
  set p := Classical.choose halg with hp
  have h_loc_16179 : ∀ n, ((p.coeff n : M) : K) ∈ IntermediateField.adjoin k s := by
    intro n
    by_cases hn : p.coeff n = 0
    · rw [hn]
      exact zero_mem _
    · refine hA k h _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩))
        (p.coeff n).2
      show ((p.coeff n : M) : K) ∈ (if h : IsAlgebraic M a then _ else ∅)
      rw [dite_eq_left_of_eq_true (eq_true halg)]
      exact Finset.mem_image.mpr ⟨p.coeff n, Polynomial.coeff_mem_coeffs hn, rfl⟩
  have hlift : p.map (algebraMap M K) ∈
      Polynomial.lifts (algebraMap (IntermediateField.adjoin k s) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h_loc_16179 n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    apply hspec.1
    apply Polynomial.map_injective _ (algebraMap M K).injective
    rw [← hq, Polynomial.map_zero]
  · have h1 := Polynomial.aeval_map_algebraMap K a q
    have h2 := Polynomial.aeval_map_algebraMap K a p
    rw [hq] at h1
    rw [← h1, h2]
    exact hspec.2

end w_arith.ValuedFieldExtensions_1
