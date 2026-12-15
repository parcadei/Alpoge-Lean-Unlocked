module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure RelativeSubmoduleMeasure (R : Type) [CommRing R] extends int_102.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toint_102.Sub ι → toint_102.Sub ι → ℝ≥0∞
  ree_100 : ∀ {ι} [Fintype ι] {A B : toint_102.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_right : ∀ {ι} [Fintype ι] (A B : toint_102.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toint_102.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toint_102.Sub ι) (B : toint_102.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.exi_108 t)

structure RelativeSubmoduleMeasure.MonotoneChainCompleteness {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toint_102.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toint_102.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure CompleteStrictRank (R : Type) [CommRing R] extends RelativeSubmoduleMeasure.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toint_102.Sub ι}, rel A B = 0 → A ≤ B
  complete : toRelativeSubmoduleMeasure.MonotoneChainCompleteness

structure Fin_101 (R : Type) [CommRing R] extends CompleteStrictRank.{u} R where
  fin : rel (⊤ : toint_102.Sub Unit) ⊥ ≠ ∞

structure SubobjectDistanceAxioms {R : Type} [CommRing R] (M : int_102.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  ree_100 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_right : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.exi_108 t)
@[reducible] def RelativeSubmoduleMeasure.reindex_bounded_family {R : Type} [CommRing R] (M : int_102.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : SubobjectDistanceAxioms M rel) :
    RelativeSubmoduleMeasure.{u} R where
  toint_102 := M
  rel := rel
  ree_100 := h.ree_100
  rel_inf_right := h.rel_inf_right
  rel_add := h.rel_add
  rel_map := h.rel_map
structure StrictCompleteRelativeMeasure {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toint_102.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.MonotoneChainCompleteness
  fin : M.rel (⊤ : M.toint_102.Sub Unit) ⊥ ≠ ∞
@[reducible] def Fin_101.reindex_bounded_family {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) (h : StrictCompleteRelativeMeasure M) :
    Fin_101.{u} R where
  toRelativeSubmoduleMeasure := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end Ari_102
