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
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : BlockNormalForm l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem box_parametrization_bot : l (⊥ : M.Sub ι) = 0 := by
  have := h.matrix_map_compatibility (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, int_102.Sub.map_bot_1] at this
  linarith

theorem length_map_of_injective (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction_1 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.matrix_map_compatibility t A, this, h.box_parametrization_bot, zero_add]

theorem dimension_eq_of_injective_projection (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.length_map_of_injective (complexity_select_option R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (int_102.Sub.ext fun y => int_102.Sub.mem_map_reindex_iff.trans (hA y).symm)
  · rw [action_select_eq_comp] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem sum_index_submodule (A : M.Sub ι) (B : M.Sub κ) : l (A.sum_index_submodule B) = l A + l B := by
  have exists_det_difference_representation : ∀ x : ι ⊕ κ → M.W, x ∈ (int_102.Sub.exi_108 (complexity_select_option R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => int_102.Sub.mem_selection_preimage_iff
  rw [h.matrix_map_compatibility (complexity_select_option R Sum.inr) (A.sum_index_submodule B)]
  congr 1
  · refine h.dimension_eq_of_injective_projection _ A (fun x hx _ => (exists_det_difference_representation x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (exists_det_difference_representation _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (int_102.Sub.ext fun y => int_102.Sub.mem_map_reindex_iff.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem subspace_correspondence_map_sup (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.exi_108 t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, arithmeticAction_1 M.W (Matrix.fromCols t 1) x = arithmeticAction_1 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [arithmetic_action_from_cols, one_matrix_action]; rfl
  rw [← h.sum_index_submodule A B, h.matrix_map_compatibility (Matrix.fromCols t 1) (A.sum_index_submodule B), add_comm]
  congr 1
  · refine (h.dimension_eq_of_injective_projection _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : arithmeticAction_1 M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-arithmeticAction_1 M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : arithmeticAction_1 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, int_102.Sub.mem_matrix_preimage_iff.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (int_102.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, wed_100, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, wed_100⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem transported_relation_axioms : SubobjectDistanceAxioms M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  ree_100 e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  rel_inf_right A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.subspace_correspondence_map_sup t A B]

end BlockNormalForm
end Ari_102.MatrixSubspace
