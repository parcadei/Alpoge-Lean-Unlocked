import P.PresentationMatrixData_M49779

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace polynomial_image_condition

def exists_complementary_rank_minor {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_range_minor_eq_top {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (exists_complementary_rank_minor A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end polynomial_image_condition

open polynomial_image_condition in
theorem polynomial_image_condition_holds : polynomial_image_condition := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, hlo_136, hli⟩ := exists_linearIndependent' F (exists_complementary_rank_minor A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (exists_complementary_rank_minor A ν ∘ a)) := by
    rw [hlo_136, span_range_minor_eq_top A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (exists_complementary_rank_minor A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, exists_complementary_rank_minor]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end w_arith.RelativeForm_1.ProjectiveImageCriterion
