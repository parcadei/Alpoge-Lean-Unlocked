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
    obtain ⟨v, wed_100⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [SubmoduleExpr.eval, wed_100, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, wed_100⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [SubmoduleExpr.eval, wed_100, hv']⟩
  | map t _ h =>
    obtain ⟨v, wed_100⟩ := h
    exact ⟨.map t v, fun M U => by simp only [SubmoduleExpr.eval, wed_100]⟩
  | comap t _ h =>
    obtain ⟨v, wed_100⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [SubmoduleExpr.eval, wed_100]⟩

private theorem SubmoduleExpr.exists_expression_eval_finset_inf {J : Type} (s : Finset J) (w : J → SubmoduleExpr R A ι) : ∃ w' : SubmoduleExpr R A ι,
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [SubmoduleExpr.eval, matrix_preimage_zero, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, wed_100⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [SubmoduleExpr.eval, wed_100, Finset.inf_insert]⟩

private theorem SubmoduleExpr.exists_expr_eval_constant_product (w : SubmoduleExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.wei_100 fun _ : κ => w.eval U := by
  obtain ⟨v, wed_100⟩ := SubmoduleExpr.exists_expression_eval_finset_inf (Finset.univ : Finset κ) fun j => .comap (complexity_select_option R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [wed_100, Sub.coordinate_product_eq_inf]; rfl⟩

open Classical in
private theorem SubmoduleExpr.exists_bilinear_evaluation (w : SubmoduleExpr R A ι) (w' : SubmoduleExpr R A κ) : ∃ p : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).sum_bilinear_columns_mul_transpose (w'.eval U) := by
  obtain ⟨v, wed_100⟩ := SubmoduleExpr.exists_expr_eval_constant_product w κ
  obtain ⟨v', hv'⟩ := SubmoduleExpr.exists_expr_eval_constant_product w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.sum_bilinear_columns_mul_transpose, ← wed_100, ← hv']; rfl⟩

theorem SubmoduleExpr.eventually_eval_mem_of_closed {I : Type*} {l : Filter I} {M : I → int_102.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, int_102.Closed_1 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubmoduleExpr R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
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
  obtain ⟨w, rfl⟩ := (int_102.generated_iff_exists_expr _ S).1 hS
  obtain ⟨w', rfl⟩ := (int_102.generated_iff_exists_expr _ T).1 hT
  obtain ⟨v, wed_100⟩ := SubmoduleExpr.exists_expr_eval_reindex Subtype.val w
  obtain ⟨v', hv'⟩ := SubmoduleExpr.exists_expr_eval_reindex Subtype.val w'
  obtain ⟨q, hq⟩ := SubmoduleExpr.exists_bilinear_evaluation v v'
  have e := SubmoduleExpr.eventually_eval_mem_of_closed c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := SubmoduleExpr.eventually_eval_mem_of_closed c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, Fin_101.eta_100 (M := M i) (q.eval (U i)) = Fin_101.eta_100 (v.eval (U i)) * Fin_101.eta_100 (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, wed_100, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, wed_100, hv'] at this

end Ari_102
