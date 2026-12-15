module

public import P.Core_M84332
import P.RelNeTopOfGenericFiberwise_M96151
import P.MemBotOfEmptyVariables_M47759
import P.AnalyticDirectionalEstimate_M48915

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

abbrev cast_int_matrix (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def matrix_row_condition {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem exists_matrix_left_inverse {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    matrix_row_condition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem row_condition_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : matrix_row_condition v ↔ Function.Surjective (arithmeticAction_1 R v) := by
  classical
  exact exists_matrix_left_inverse.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem matrix_row_condition.exists_independent_test_columns {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : matrix_row_condition t) : matrix_row_condition (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem matrix_row_condition.compare_local_measure_profiles {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : matrix_row_condition (Matrix.fromRows k p)) : matrix_row_condition k :=
  row_condition_iff_surjective.2 fun y =>
    let ⟨x, hx⟩ := row_condition_iff_surjective.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((arithmetic_action_from_rows k p x).symm.trans hx)).1⟩

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R}

def Sub.is_unit_of_specialized_block_matrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.homogeneous_gradient_estimate (fun j => v j i) (U i)

theorem Sub.block_subspace_eq_map_product {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.is_unit_of_specialized_block_matrix v U = (Sub.wei_100 U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.finset_sup_val ..).trans (Finset.sup_univ_eq_iSup _)).trans (MatrixSubspaces_1.isup_column_images_eq_product_map v U))
theorem Sub.mem_span_algebra_map {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.is_unit_of_specialized_block_matrix v U).map p = Sub.is_unit_of_specialized_block_matrix (p * v) U := by
  rw [Sub.block_subspace_eq_map_product, Sub.block_subspace_eq_map_product]
  exact Sub.ring_map_comp_compatible ..
private theorem Sub.map_coordinate_submodule {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.wei_100 U).map t = Sub.is_unit_of_specialized_block_matrix (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.block_subspace_eq_map_product (Matrix.of fun r j => t r ((), j)) U).symm
end int_102

theorem Fin_101.column_gradient_estimate {R : Type} [CommRing R] {M : Fin_101.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (int_102.Sub.is_unit_of_specialized_block_matrix v U : M.Sub ρ) = ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive SubmoduleExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubmoduleExpr R A Unit
  | bot (ι : Type) [Fintype ι] : SubmoduleExpr R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubmoduleExpr R A ι) : SubmoduleExpr R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubmoduleExpr R A ι) : SubmoduleExpr R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpr R A ι) : SubmoduleExpr R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpr R A κ) : SubmoduleExpr R A ι

inductive MatrixExpression (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : MatrixExpression R A Unit
  | sum_index_submodule {ι κ : Type} [Fintype ι] [Fintype κ] (e : MatrixExpression R A ι) (e' : MatrixExpression R A κ) : MatrixExpression R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : matrix_row_condition t) (e : MatrixExpression R A ι) : MatrixExpression R A κ
  | presentation_condition_combine {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : MatrixExpression R A ι) (e' : MatrixExpression R A κ) :
      MatrixExpression R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubmoduleExpr.eval {M : int_102.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubmoduleExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubmoduleExpr.bot _ _ _ _ _ => ⊥
  | _, _, @SubmoduleExpr.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubmoduleExpr.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubmoduleExpr.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubmoduleExpr.comap _ _ _ _ _ _ _ t w => (w.eval U).exi_108 t

def MatrixExpression.eval {M : int_102.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], MatrixExpression R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @MatrixExpression.sum_index_submodule _ _ _ _ _ _ _ e e' => (e.eval U).sum_index_submodule (e'.eval U)
  | _, _, @MatrixExpression.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @MatrixExpression.presentation_condition_combine _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).exi_108 t

theorem int_102.generated_iff_exists_expr {M : int_102.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    int_102.GeneratedSublattice (Set.range U) ι S ↔ ∃ w : SubmoduleExpr R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem SubmoduleExpr.exists_term_elim_top {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) : ∃ d : FiniteMatrix_2.FiniteMatrixPresentation R (Option A) ι,
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_gen]; rfl⟩
  | bot ι => exact ⟨.box_parametrization_bot ι, fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_box_bot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.presentation_condition_combine 1 d', fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_combine_eq_inf, int_102.Sub.comap_valuation_eq_one_iff_3, SubmoduleExpr.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.ana_100 d', fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_sup, SubmoduleExpr.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.ring_expr_eval_map, SubmoduleExpr.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(FiniteMatrix_2.FiniteMatrixPresentation.pow none _).presentation_condition_combine t d, fun M U => by
      rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_combine_eq_inf, FiniteMatrix_2.FiniteMatrixPresentation.eval_presentation_pow, Option.elim_none, int_102.Sub.mul_pow_factorization, top_inf_eq, SubmoduleExpr.eval, hd]⟩

private theorem MatrixExpression.exists_term_elim_top {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) : ∃ d : FiniteMatrix_2.FiniteMatrixPresentation R A ι, d.matrix_row_condition ∧
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, FiniteMatrix_2.FiniteMatrixPresentation.generator_matrix_row_condition a, fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_gen]; rfl⟩
  | sum_index_submodule _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.sum_index_submodule d', h.sum_index_submodule h', fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_sum_index_submodule, MatrixExpression.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (row_condition_iff_surjective.1 ht), fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.ring_expr_eval_map, MatrixExpression.eval, hd]⟩
  | presentation_condition_combine t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.presentation_condition_combine t d', h.presentation_condition_combine t h', fun M U => by rw [FiniteMatrix_2.FiniteMatrixPresentation.eval_combine_eq_inf, MatrixExpression.eval, hd, hd']⟩

theorem SubmoduleExpr.exists_invertible_matrix_of_composition {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        w.eval U = (int_102.Sub.wei_100 (fun j => (a j).elim ⊤ U) ⊓ int_102.Sub.exi_108 k ⊥).map p :=
  let ⟨d, hd⟩ := w.exists_term_elim_top
  let ⟨n, m, a, k, p, _, h⟩ := d.exists_finite_matrix_presentation
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem MatrixExpression.exists_invertible_matrix_of_composition {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      matrix_row_condition (Matrix.fromRows k p) ∧ ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        e.eval U = (int_102.Sub.wei_100 (fun j => U (a j)) ⊓ int_102.Sub.exi_108 k ⊥).map p :=
  let ⟨d, exists_theta_mem_mul_with_smul_identity, hd⟩ := e.exists_term_elim_top
  let ⟨n, m, a, k, p, surj, h⟩ := d.exists_finite_matrix_presentation
  ⟨n, m, a, k, p, row_condition_iff_surjective.2 (surj exists_theta_mem_mul_with_smul_identity), fun M U => (hd M U).trans (h M U)⟩

theorem SubmoduleExpr.exists_unit_subobject_bound {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : Fin_101.{u} R) (U : A → M.Sub Unit), Fin_101.eta_100 (M := M) (w.eval U) =
        Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => (a j).elim ⊤ U) -
          Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.exists_invertible_matrix_of_composition
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, FiniteMatrix_2.map_bottom_twice, int_102.Sub.map_coordinate_submodule, int_102.Sub.map_coordinate_submodule]
theorem SubmoduleExpr.measure_matrix_convergence {I : Type*} (l : Filter I) (M : I → Fin_101.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : Fin_101.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => Fin_101.eta_100 (M := M i) (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (Fin_101.eta_100 (M := N) (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) :
    Tendsto (fun i => Fin_101.eta_100 (M := M i) (w.eval (U i))) l (𝓝 (Fin_101.eta_100 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := SubmoduleExpr.exists_unit_subobject_bound.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem SubmoduleExpr.controlled_indicator_product {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) : ∃ (l : List A), ∀ (M : Fin_101.{u} R)
    (U V : A → M.Sub Unit), Con_101.is_term_conditional_prod (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => Con_101.is_term_conditional_prod (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [SubmoduleExpr.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (Con_101.controlled_product_self _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (Con_101.symm_rel_triangle _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((Con_101.controlled_product_inf_le_1 ..).trans (h ..)) ?_)
    rw [SubmoduleExpr.eval, inf_comm, inf_comm (w.eval V)]
    exact (Con_101.controlled_product_inf_le_1 ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (Con_101.symm_rel_triangle _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((Con_101.join_contraction ..).trans (h ..)) ?_)
    rw [SubmoduleExpr.eval, sup_comm, sup_comm (w.eval V)]
    exact (Con_101.join_contraction ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (Fin_101.controlled_product_with_indicator_map_le_1 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (Fin_101.controlled_product_map_le ..).trans (h ..)⟩
theorem exists_integer_polynomial_span_multiple {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : int_102.{u} ℚ) (U : κ → M.Sub Unit), int_102.Sub.is_unit_of_specialized_block_matrix v U = int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [int_102.Sub.block_subspace_eq_map_product, int_102.Sub.block_subspace_eq_map_product, ← int_102.Sub.map_unit_smul unit (fun j p => cast_int_matrix ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace CommensurableSublatticeFamily
variable (N : CommensurableSublatticeFamily.{u} R)
private theorem map_mem_of_row_condition {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : matrix_row_condition t)
    {S : N.toint_102.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := exists_matrix_left_inverse.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_mem_of_sup_inf_closed {U : A → N.toint_102.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : MatrixExpression R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | sum_index_submodule _ _ a b => exact N.sum_index_mem _ a _ b
  | map t ht _ a => exact N.map_mem_of_row_condition ht a
  | presentation_condition_combine t _ _ a b => exact N.inf_matrix_preimage t _ a _ b
theorem matrix_image_mem {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (wed_100 : matrix_row_condition v)
    {U : κ → N.toint_102.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : int_102.Sub.is_unit_of_specialized_block_matrix v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := wed_100
  rw [int_102.Sub.block_subspace_eq_map_product]
  refine N.map_mem_of_row_condition (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (indexed_comap_inf_mem hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def GeneralPosition_1 (U : A → N.toint_102.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : MatrixExpression R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end CommensurableSublatticeFamily

theorem MatrixExpression.exists_compatible_matrix_rows {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      matrix_row_condition v ∧ matrix_row_condition v' ∧ ∀ (N : CommensurableSublatticeFamily.{u} R) (U : A → N.toint_102.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.compact_chart_density_gluing (e.eval U) = N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U (a j)) - N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, exists_theta_mem_mul_with_smul_identity, h⟩ := e.exists_invertible_matrix_of_composition
  refine ⟨n, m, a, _, _, exists_theta_mem_mul_with_smul_identity.exists_independent_test_columns, exists_theta_mem_mul_with_smul_identity.compare_local_measure_profiles.exists_independent_test_columns, fun N U hU => ?_⟩
  rw [h, FiniteMatrix_2.chart_gluing_of_row_map N _ k p (N.map_mem_of_row_condition exists_theta_mem_mul_with_smul_identity (CommensurableSublatticeFamily.indexed_comap_inf_mem fun j => hU (a j))),
    int_102.Sub.map_coordinate_submodule, int_102.Sub.map_coordinate_submodule]
theorem MatrixExpression.matrix_relation_of_equal_tests (N N' : CommensurableSublatticeFamily.{u} R) (U : A → N.toint_102.Sub Unit) (U' : A → N'.toint_102.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), matrix_row_condition v →
      N'.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U' (a j)) = c * N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : MatrixExpression R A ι) : N'.compact_chart_density_gluing (e.eval U') = c * N.compact_chart_density_gluing (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have compact_chart_density_gluing : ∀ e : MatrixExpression R A ι, N'.compact_chart_density_gluing (e.eval U') = c * N.compact_chart_density_gluing (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', wed_100, hv', value⟩ := e.exists_compatible_matrix_rows
    rw [value N U hU, value N' U' hU', h v a wed_100, h v' a hv', mul_sub]
  have rel : ∀ (P : CommensurableSublatticeFamily.{u} R) (V : A → P.toint_102.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.compact_chart_density_gluing (e.eval V) - P.compact_chart_density_gluing ((e.presentation_condition_combine 1 e').eval V)) := fun P V hV => by
    rw [MatrixExpression.eval, int_102.Sub.comap_valuation_eq_one_iff_3]
    exact CommensurableSublatticeFamily.rel_eq_of_real ⟨_, P.eval_mem_of_sup_inf_closed hV e⟩ ⟨_, P.eval_mem_of_sup_inf_closed hV e'⟩
  refine ⟨compact_chart_density_gluing e, ?_⟩
  rw [rel N U hU, rel N' U' hU', compact_chart_density_gluing, compact_chart_density_gluing, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end Ari_102
