module
public import P.GeneralPosition_M90956
public import P.BasePowMono_M19577
public import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open int_102 int_102.Sub

omit [Fintype κ] in
theorem row_condition_iff_right_inverse [DecidableEq κ] {t : Matrix κ ι R} : matrix_row_condition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem row_condition_reindex {f : κ → ι} (hf : Function.Injective f) : matrix_row_condition (reindex_matrix R f) := by
  classical exact row_condition_iff_right_inverse.2 ⟨_, reindex_mul_transpose hf⟩

theorem row_condition_from_cols_identity [DecidableEq κ] (t : Matrix κ ι R) : matrix_row_condition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  row_condition_iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem int_102.Sub.map_pow_of_row_condition {M : int_102.{u} R} {t : Matrix κ ι R} (h : matrix_row_condition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := row_condition_iff_right_inverse.1 h
  exact map_id_pow hs U

private theorem rel_comap_le (M : RelativeSubmoduleMeasure.{u} R) (t : Matrix κ ι R) (B B' : M.toint_102.Sub κ) :
    M.rel (B.exi_108 t) (B'.exi_108 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.exi_108 t) B', ← M.rel_sup_right_1 B B']
  exact M.rel_monotone_left (sup_le_sup_right (map_comap_le_1 t B) _) _

namespace MatrixExpression
def matrix_expression_transport (f : A → B) : ∀ {ι : Type} [Fintype ι], MatrixExpression R A ι → MatrixExpression R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @MatrixExpression.sum_index_submodule _ _ _ _ _ _ _ e e' => .sum_index_submodule (e.matrix_expression_transport f) (e'.matrix_expression_transport f)
  | _, _, @MatrixExpression.map _ _ _ _ _ _ _ t h e => .map t h (e.matrix_expression_transport f)
  | _, _, @MatrixExpression.presentation_condition_combine _ _ _ _ _ _ _ t e e' => .presentation_condition_combine t (e.matrix_expression_transport f) (e'.matrix_expression_transport f)

variable {M : int_102.{u} R}
theorem eval_reindexed_expression (f : A → B) (U : B → M.Sub Unit) (e : MatrixExpression R A ι) : (e.matrix_expression_transport f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [matrix_expression_transport, eval, Function.comp_apply, *]

theorem eval_mono {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : MatrixExpression R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | sum_index_submodule _ _ ih ih' => exact Sub.sum_index_submodule_mono ih ih'
  | map t _ _ ih => exact Sub.map_monomial_1 t ih
  | presentation_condition_combine t _ _ ih ih' => exact inf_le_inf ih (Sub.monotone_setoid_comap t ih')

theorem eval_constant_eq_power (V : M.Sub Unit) (e : MatrixExpression R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit_1 V).symm
  | sum_index_submodule _ _ ih ih' => simp only [eval, ih, ih', pow_sum_index]
  | map t h _ ih =>
    simp only [eval, ih]
    exact int_102.Sub.map_pow_of_row_condition h V
  | presentation_condition_combine t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.map_le_iff_le_comap_2.1 (map_pow_le_pow_1 t V))

private theorem exists_matrix_expression_of_pow (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : MatrixExpression R A ι, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : MatrixExpression R A κ, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (row_condition_reindex hf) e, fun M U => by
    simp only [eval, he]
    exact int_102.Sub.map_pow_of_row_condition (row_condition_reindex hf) _⟩

theorem exists_unit_factorization_at_simple_root (a : A) (ι : Type) [Fintype ι] :
    ∃ e : MatrixExpression R A ι, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : MatrixExpression R A ι, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (exists_matrix_expression_of_pow a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (pow_unit_1 _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact exists_matrix_expression_of_pow a e.symm.injective h
  · refine exists_matrix_expression_of_pow a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.sum_index_submodule (.gen a), fun M U => ?_⟩
    simp only [eval, he, pow_sum_index, pow_unit_1]

theorem matrix_expression_nonempty (a : A) (ι : Type) [Fintype ι] : Nonempty (MatrixExpression R A ι) :=
  (exists_unit_factorization_at_simple_root.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem eval_relation_le_sum (e : MatrixExpression R A ι) : ∃ l : List A, ∀ (M : RelativeSubmoduleMeasure.{u} R) (U V : A → M.toint_102.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | sum_index_submodule _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.relative_sum_index, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.relation_map_eq_join_kernel]
    exact M.rel_antitone_right_1 _ le_sup_left
  | presentation_condition_combine t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.relation_inf_le_add _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((rel_comap_le M t _ _).trans (hl' M U V))

variable {M : RelativeSubmoduleMeasure.{u} R}
theorem rel_eval_ne_top {U V : A → M.toint_102.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : MatrixExpression R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := eval_relation_le_sum e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem square_corner_bounds_eval_1 {α : Type} {l : Filter α} {U V : α → A → M.toint_102.Sub Unit}
    (h : ∀ a, M.SquareCornerBounds l (fun x => U x a) fun x => V x a) (e : MatrixExpression R A ι) :
    M.SquareCornerBounds l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := eval_relation_le_sum e
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem eventually_pow_le_eval {M : int_102.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : MatrixExpression R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, pow_unit_1] using h a
  | sum_index_submodule _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (pow_sum_index _).trans_le (Sub.sum_index_submodule_mono hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (int_102.Sub.map_pow_of_row_condition ht _).symm.trans_le (Sub.map_monomial_1 t hx)
  | presentation_condition_combine t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.map_le_iff_le_comap_2.1 (map_pow_le_pow_1 t _)).trans (Sub.monotone_setoid_comap t hx.2))
end MatrixExpression

theorem RelativeSubmoduleMeasure.relation_map_from_rows (M : RelativeSubmoduleMeasure.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : matrix_row_condition (Matrix.fromRows k p)) {P : M.toint_102.Sub ι} {V : M.toint_102.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ exi_108 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : reindex_matrix R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [row_selection_mul]
  have hp : reindex_matrix R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [row_selection_mul]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (int_102.Sub.map_pow_of_row_condition h V).symm.trans_le (Sub.map_monomial_1 _ hV)
  set K := exi_108 (reindex_matrix R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toint_102.Sub μ)
  have exists_det_difference_representation : K ⊓ exi_108 (reindex_matrix R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.mem_bot_of_empty_variables.2 <| funext fun j => by
      rw [mem_inf_iff_1, mem_reindex_comap_iff, mem_reindex_comap_iff, Sub.mem_bot_of_empty_variables, Sub.mem_bot_of_empty_variables] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (reindex_matrix R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.map_monomial_1 _ inf_le_left).trans (map_pow_le_pow_1 _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨aeval_mem_submodule_pow.2 fun j => ?_, mem_reindex_comap_iff.2 (Sub.mem_bot_of_empty_variables.2 rfl)⟩,
      by rw [reindex_matrix_action]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, aeval_mem_submodule_pow.1 hy i]
  rw [M.rel_eq_map_add_kernel (reindex_matrix R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.ring_map_comp_compatible, hk,
    int_102.Sub.map_pow_of_row_condition (row_condition_reindex Sum.inl_injective)]
  congr 1
  rw [M.rel_eq_of_inf_eq (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.rel_map_of_disjoint_kernel (reindex_matrix R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans exists_det_difference_representation.le)),
    ← Sub.map_inf_comap, Sub.matrix_pullback_comp, hk, Sub.ring_map_comp_compatible, hp, hV']

end Ari_102
