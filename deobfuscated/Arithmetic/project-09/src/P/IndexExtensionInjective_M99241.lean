module
public import P.RelationTermSubstitution_M51548

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality

open Classical in
private theorem inl_mem_relation_substitution (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ relation_term_substitution X S a := by
  push Not at h
  simp [relation_term_substitution, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem inr_mem_relation_substitution (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ relation_term_substitution X S a := by
  simp [relation_term_substitution, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def split_coordinate_index (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → relation_term_substitution X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, inl_mem_relation_substitution X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, inr_mem_relation_substitution X S a t ht⟩

private theorem index_extension_injective (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (split_coordinate_index X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [split_coordinate_index] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem finite_family_field_condition : arithmetic_extension_condition := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (split_coordinate_index X S a) (index_extension_injective X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ relation_term_substitution X S a := by
        intro hm
        simp only [relation_term_substitution, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [extended_variable_polynomial_1, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, AnalyticLocalSection.y, sub_eq_zero] at h0
      simpa [extended_coordinate_assignment, shadow_coordinates_1, split_coordinate_index, h, AnalyticLocalSection.y] using h0
    · simp [extended_coordinate_assignment, shadow_coordinates_1, split_coordinate_index, h]
  · simp [extended_coordinate_assignment, shadow_coordinates, split_coordinate_index, AnalyticLocalSection.y]
  · simp [extended_coordinate_assignment, shadow_coordinates, split_coordinate_index]

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
