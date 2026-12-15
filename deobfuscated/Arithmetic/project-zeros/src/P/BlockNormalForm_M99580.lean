module

public import P.FiniteRankMeasure_M03434

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.MatrixSubspace

variable {R : Type} [CommRing R] {M : int_102.{0} R}

structure BlockNormalForm (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  matrix_map_compatibility : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ int_102.Sub.exi_108 t ⊥) + l (A.map t)

namespace BlockNormalForm
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : BlockNormalForm l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem box_parametrization_bot : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.matrix_map_compatibility (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem length_map_of_injective (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction_1 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := le_bot_iff.1 <| int_102.Sub.le_iff_pointwise.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.matrix_map_compatibility t A, e, h.box_parametrization_bot, zero_add]

private theorem length_eq_of_injective_restriction {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (complexity_select_option R f) from int_102.Sub.ext fun y => by rw [hA, int_102.Sub.mem_map_reindex_iff]]
  exact (h.length_map_of_injective _ X fun x hx h0 => hX x hx (by rwa [action_select_eq_comp] at h0)).symm

theorem dimension_eq_of_injective_projection (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.length_eq_of_injective_restriction _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem sum_index_submodule (A : M.Sub ι) (B : M.Sub κ) : l (A.sum_index_submodule B) = l A + l B := by
  rw [h.matrix_map_compatibility (complexity_select_option R Sum.inl), add_comm, show (A.sum_index_submodule B).map (complexity_select_option R Sum.inl) = A from
    int_102.Sub.ext fun y => int_102.Sub.mem_map_reindex_iff.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (int_102.Sub.mem_sum_index_submodule_iff.1 hx).1,
      fun hy => ⟨Sum.elim y 0, int_102.Sub.mem_sum_index_submodule_iff.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.length_eq_of_injective_restriction Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [int_102.Sub.mem_sum_index_submodule_iff] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem subspace_correspondence_map_sup (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.exi_108 t) = l A + l B := by
  classical
  have hI : (A.sum_index_submodule B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, int_102.Sub.mem_sum_index_submodule_iff, arithmetic_action_from_cols]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.sum_index_submodule B ⊓ int_102.Sub.exi_108 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.exi_108 t) := by
    refine h.dimension_eq_of_injective_projection _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [int_102.Sub.mem_sum_index_submodule_iff, arithmetic_action_from_cols, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-arithmeticAction_1 M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.matrix_map_compatibility (Matrix.fromCols t 1) (A.sum_index_submodule B), h.sum_index_submodule A B]

theorem transported_relation_axioms : SubobjectDistanceAxioms M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  ree_100 hAB := by simp [inf_eq_left.2 hAB]
  rel_inf_right A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.subspace_correspondence_map_sup t A B]

end BlockNormalForm
end Ari_102.MatrixSubspace
