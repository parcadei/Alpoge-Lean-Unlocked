module
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem edge_embedding_compatible.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : edge_embedding_compatible O K₀ K₁) (h₁₂ : edge_embedding_compatible O K₁ K₂)
    (hle : K₀ ≤ K₁) : edge_embedding_compatible O K₀ K₂ := by
  intro Ξ h_loc_23822
  obtain ⟨h_loc_24292, h_arg_2111, h₁⟩ := h₁₂ Ξ h_loc_23822
  obtain ⟨h_loc_11587, h_mem_2376, h₀⟩ := h₀₁ h_loc_24292 h_arg_2111
  refine ⟨h_loc_11587, h_mem_2376, fun strict D hD => ?_⟩
  obtain ⟨D₁, h_le_6526, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, h_loc_679, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (h_loc_679 x (hle hx)).trans (h_le_6526 x hx), hb₂⟩

def intermediate_field_transform (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem mem_iff_is_algebraic {K : IntermediateField ℚ M} {x : M} : x ∈ intermediate_field_transform K ↔ IsAlgebraic K x := by
  rw [intermediate_field_transform, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_field_extension (K : IntermediateField ℚ M) : K ≤ intermediate_field_transform K := fun x hx =>
  mem_iff_is_algebraic.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem is_alg_closed_intermediate_closure [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (intermediate_field_transform K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem edge_embedding_compatible_1 [IsAlgClosed M] (alg : absolute_value_bound_condition_2) (h_arg_81 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : edge_embedding_compatible O K (intermediate_field_transform K) := by
  classical
  intro Ξ h_loc_23822
  choose! h_loc_11587 h_mem_2376 h using fun x (hx : x ∈ Ξ) => alg M O h_arg_81 K x (mem_iff_is_algebraic.1 (h_loc_23822 x hx))
  refine ⟨Ξ.biUnion h_loc_11587, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact h_mem_2376 x hx g hg

theorem absolute_value_valuation_criterion : top_edge_compatibility_of_singleton_and_bound := by
  intro alg simple M _ _ _ O h_arg_81 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ edge_embedding_compatible O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨intermediate_field_transform K₀, le_field_extension K₀, is_alg_closed_intermediate_closure K₀, by simp,
        edge_embedding_compatible_1 alg h_arg_81 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, ring_hom_ext_of_surjective_mod⟩ := ih
      have h_mem_1872 : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨intermediate_field_transform (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (h_mem_1872.trans (le_field_extension _)), is_alg_closed_intermediate_closure _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_field_extension _ hx
        · exact le_field_extension _ (h_mem_1872 (hs y hy))
      · exact (ring_hom_ext_of_surjective_mod.trans (simple M O L hL x) hKL).trans (edge_embedding_compatible_1 alg h_arg_81 _) (hKL.trans h_mem_1872)
  intro Ξ _
  obtain ⟨L, -, -, hs, ring_hom_ext_of_surjective_mod⟩ := key Ξ
  exact ring_hom_ext_of_surjective_mod Ξ hs

end w_arith.V.bombieri_lang_height_hypothesis
