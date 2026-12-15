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
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem row_condition_reindex {f : κ → ι} (hf : Function.Injective f) : matrix_row_condition (reindex_matrix R f) := by
  classical
  exact ⟨(reindex_matrix R f).transpose, fun j j' => by rw [reindex_mul_transpose hf, Matrix.one_apply]⟩

theorem row_condition_from_cols_identity [DecidableEq κ] (t : Matrix κ ι R) : matrix_row_condition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  row_condition_iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem int_102.Sub.map_pow_of_row_condition {M : int_102.{u} R} {t : Matrix κ ι R} (h : matrix_row_condition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := row_condition_iff_right_inverse.1 h
  exact map_id_pow hs U

namespace MatrixExpression

def matrix_expression_transport (f : A → B) : ∀ {ι : Type} [Fintype ι], MatrixExpression R A ι → MatrixExpression R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @MatrixExpression.sum_index_submodule _ _ _ _ _ _ _ e e' => .sum_index_submodule (e.matrix_expression_transport f) (e'.matrix_expression_transport f)
  | _, _, @MatrixExpression.map _ _ _ _ _ _ _ t h e => .map t h (e.matrix_expression_transport f)
  | _, _, @MatrixExpression.presentation_condition_combine _ _ _ _ _ _ _ t e e' => .presentation_condition_combine t (e.matrix_expression_transport f) (e'.matrix_expression_transport f)

variable {M : int_102.{u} R}

theorem eval_reindexed_expression (f : A → B) (U : B → M.Sub Unit) (e : MatrixExpression R A ι) : (e.matrix_expression_transport f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | sum_index_submodule e e' ih ih' => simp only [matrix_expression_transport, eval, ih, ih']
  | map t h e ih => simp only [matrix_expression_transport, eval, ih]
  | presentation_condition_combine t e e' ih ih' => simp only [matrix_expression_transport, eval, ih, ih']

theorem eval_mono {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : MatrixExpression R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | sum_index_submodule e e' ih ih' => exact sum_index_submodule_mono ih ih'
  | map t _ e ih => exact map_monomial_1 t ih
  | presentation_condition_combine t e e' ih ih' => exact inf_le_inf ih (monotone_setoid_comap t ih')

theorem eval_constant_eq_power (V : M.Sub Unit) (e : MatrixExpression R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit_1 V).symm
  | sum_index_submodule e e' ih ih' => rw [eval, ih, ih', pow_sum_index]
  | map t h e ih => rw [eval, ih, map_pow_of_row_condition h]
  | presentation_condition_combine t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (map_le_iff_le_comap_2.1 (map_pow_le_pow_1 t V))]

theorem matrix_expression_nonempty (a : A) (ι : Type) [Fintype ι] : Nonempty (MatrixExpression R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (MatrixExpression R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (row_condition_reindex e.symm.injective)⟩
  · exact ⟨(MatrixExpression.gen a).map _ (row_condition_reindex (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.sum_index_submodule (.gen a)).map _ (row_condition_reindex (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem exists_unit_factorization_at_simple_root (a : A) (ι : Type) [Fintype ι] :
    ∃ e : MatrixExpression R A ι, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := matrix_expression_nonempty (R := R) a ι
  exact ⟨e.matrix_expression_transport fun _ => a, fun M U => by rw [eval_reindexed_expression]; exact eval_constant_eq_power (U a) e⟩

theorem eval_relation_le_sum (e : MatrixExpression R A ι) : ∃ l : List A, ∀ (M : RelativeSubmoduleMeasure.{u} R) (U V : A → M.toint_102.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | sum_index_submodule e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.relative_sum_index]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_map_le t _ _).trans (h M U V)⟩
  | presentation_condition_combine t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.relation_inf_le_add _ _ _ _).trans (add_le_add (h M U V) ((M.rel_comap_le t _ _).trans (h' M U V)))

variable {M : RelativeSubmoduleMeasure.{u} R}

theorem rel_eval_ne_top {U V : A → M.toint_102.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : MatrixExpression R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.eval_relation_le_sum
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem square_corner_bounds_eval_1 {α : Type} {l : Filter α} {U V : α → A → M.toint_102.Sub Unit}
    (h : ∀ a, M.SquareCornerBounds l (fun x => U x a) fun x => V x a) (e : MatrixExpression R A ι) :
    M.SquareCornerBounds l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.eval_relation_le_sum
  refine .square_corner_bounds_of_tendsto_zero ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eventually_pow_le_eval {M : int_102.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : MatrixExpression R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (pow_unit_1 _).trans_le hx
  | sum_index_submodule e e' ih ih' => exact (ih.and ih').mono fun x hx => (pow_sum_index _).trans_le (sum_index_submodule_mono hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (map_pow_of_row_condition ht _).symm.trans_le (map_monomial_1 t hx)
  | presentation_condition_combine t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((map_le_iff_le_comap_2.1 (map_pow_le_pow_1 t _)).trans (monotone_setoid_comap t hx.2))
end MatrixExpression

theorem RelativeSubmoduleMeasure.relation_map_from_rows (M : RelativeSubmoduleMeasure.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : matrix_row_condition (Matrix.fromRows k p)) {P : M.toint_102.Sub ι} {V : M.toint_102.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ exi_108 k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (map_pow_of_row_condition h V).symm.trans_le (map_monomial_1 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (reindex_matrix R Sum.inl) = P.map k := by
    rw [Sub.ring_map_comp_compatible, row_selection_mul]; rfl
  have exists_det_difference_representation : P.map (Matrix.fromRows k p) ⊓ exi_108 (reindex_matrix R Sum.inl) ⊥ =
      ((P ⊓ exi_108 k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← map_inf_comap, Sub.matrix_pullback_comp, row_selection_mul, Sub.ring_map_comp_compatible, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine ext_apply_of_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [arithmetic_action_from_rows, arithmetic_action_from_rows, zero_matrix_action, show arithmeticAction_1 M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_eq_map_add_kernel (reindex_matrix R Sum.inl) hle, hfst, map_pow_of_row_condition (row_condition_reindex Sum.inl_injective), exists_det_difference_representation,
    M.rel_map_eq_rel_preimage (Matrix.fromRows 0 1), matrix_preimage_pow_of_left_inverse hsplit]

end Ari_102
