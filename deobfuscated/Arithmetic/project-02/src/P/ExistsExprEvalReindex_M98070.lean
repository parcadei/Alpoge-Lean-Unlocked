module

public import P.PowMemWittEvaluationSubmodule_M83657

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem SubmoduleExpr.exists_expr_eval_reindex (f : A → B) (w : SubmoduleExpr R A ι) :
    ∃ w' : SubmoduleExpr R B ι, ∀ (M : int_102.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.exi_108 t) (hw M U)⟩

private theorem SubmoduleExpr.exists_expr_eval_constant_product (w : SubmoduleExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.wei_100 fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : SubmoduleExpr R A (ι × κ), ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).exi_108 (complexity_select_option R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(SubmoduleExpr.bot Unit).comap 0, fun _ _ => matrix_preimage_zero _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (complexity_select_option R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [coordinate_product_eq_inf] using key Finset.univ

private theorem SubmoduleExpr.exists_bilinear_evaluation (w : SubmoduleExpr R A ι) (w' : SubmoduleExpr R A κ) : ∃ p : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).sum_bilinear_columns_mul_transpose (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := SubmoduleExpr.exists_expr_eval_constant_product.{u} w κ
  obtain ⟨b, hb⟩ := SubmoduleExpr.exists_expr_eval_constant_product.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [sum_bilinear_columns_mul_transpose, ← ha, ← hb]
  rfl

theorem SubmoduleExpr.eventually_eval_mem_of_closed {I : Type*} {l : Filter I} {M : I → int_102.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, int_102.Closed_1 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubmoduleExpr R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem Fin_101.tendsto_finite_rank_measure {I : Type*} {l : Filter I} [l.NeBot] {M : I → Fin_101.{u} R} {N : Fin_101.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι), Tendsto (fun i => Fin_101.eta_100 (M := M i) (w.eval (U i))) l
      (𝓝 (Fin_101.eta_100 (M := N) (w.eval V))))
    {𝒱 submodule_sets : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, int_102.Closed_1 (𝒱 i)) (c' : ∀ i, int_102.Closed_1 (submodule_sets i))
    (h : ∀ i, (M i).Indep (𝒱 i) (submodule_sets i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ submodule_sets i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : int_102.GeneratedSublattice (Set.range fun a : Subtype p => V a) ι S) (hT : int_102.GeneratedSublattice (Set.range fun a : Subtype p' => V a) κ T) :
    Fin_101.eta_100 (M := N) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  obtain ⟨w, rfl⟩ := (int_102.generated_iff_exists_expr _ _).1 hS
  obtain ⟨w', rfl⟩ := (int_102.generated_iff_exists_expr _ _).1 hT
  obtain ⟨s, hs⟩ := SubmoduleExpr.exists_expr_eval_reindex.{u} Subtype.val w
  obtain ⟨t, ht⟩ := SubmoduleExpr.exists_expr_eval_reindex.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := SubmoduleExpr.exists_bilinear_evaluation.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [SubmoduleExpr.eventually_eval_mem_of_closed c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    SubmoduleExpr.eventually_eval_mem_of_closed c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end Ari_102
