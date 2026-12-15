module
public import P.RelationTermSubstitution_M51548
public import P.AevalSpecialise_M08835
public import P.EffectiveFormBoundMono_M60071

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield.PolynomialSupport_3
open Fintype (card)

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem specialize_mv_polynomial {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [val_eq_hom_of_mem z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have wed_100 : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (val_eq_hom_of_mem z (hw i)).symm
  rw [wed_100] at hφ
  exact hφ

private theorem specialises_of_place_values {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : Specialises_1 w t := by
  intro f hf
  have hz := (specialize_mv_polynomial z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [val_eq_hom_of_mem z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem finite_indexed_field_criterion : intermediate_field_degree_condition_27 := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS h_loc_14065 hT ha com_102 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have h_loc_11380 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact com_102 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have hme_109 : (Sum.inl j : S.γ ⊕ τ) ∉ relation_term_substitution X S a := by simp [relation_term_substitution, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ hme_109
    simp only [extended_variable_polynomial_1, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have hme_109 : (Sum.inr s : S.γ ⊕ τ) ∉ relation_term_substitution X S a := by simp [relation_term_substitution, hi]
      have h := heq _ hme_109
      simp only [extended_variable_polynomial_1, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : polynomial_coordinate_family_condition S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (specialises_of_place_values z' _ _ fun j => hx' (.inl j)) hH h_loc_14065.1
  have blo_104 : polynomial_coordinate_family_condition (shadow_variable_support Empty S) (shadow_polynomial_substitution (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    polynomial_degree_condition_102 (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) h_loc_14065
  have house_zero_2 : ∀ i ∉ shadow_variable_support Empty S, aeval W (shadow_polynomial_substitution (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [shadow_polynomial_substitution, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [shadow_variable_support, h])
    · simp only [shadow_polynomial_substitution, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [shadow_variable_support, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have h_loc_14366 := etale _ K' ℚ (shadow_variable_support Empty S) (shadow_polynomial_substitution (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (specialises_of_place_values z' W _ h_loc_11380) house_zero_2 blo_104
  have hsize : ∀ i, Alg_102 (G (3 * g)) (extended_coordinate_assignment X S x') (W i) := fun i =>
    alg_of_size_reindex (Equiv.ofBijective _ (shadow_index_map_bijective Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (shadow_variable_support Empty S) (shadow_polynomial_substitution (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => effective_form_bound_mono (by omega) (bounded_shadow_substitution (fun k => k.elim) hS i)) h_loc_14366 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => effective_form_bound_mono (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
