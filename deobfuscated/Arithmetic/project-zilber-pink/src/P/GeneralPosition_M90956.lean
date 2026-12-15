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

private theorem exists_matrix_left_inverse {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : matrix_row_condition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem row_condition_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : matrix_row_condition v ↔ Function.Surjective (arithmeticAction_1 R v) := by
  classical
  rw [exists_matrix_left_inverse]
  refine ⟨fun ⟨s, hs⟩ y => ⟨arithmeticAction_1 R s y, by rw [matrix_action_comp_1, hs, one_matrix_action]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, binary_map_apply_eq_sum, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem matrix_row_condition.exists_independent_test_columns {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : matrix_row_condition t) : matrix_row_condition (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem matrix_row_condition.compare_local_measure_profiles {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : matrix_row_condition (Matrix.fromRows k p)) : matrix_row_condition k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R}

def Sub.is_unit_of_specialized_block_matrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.homogeneous_gradient_estimate (fun j => v j i) (U i)

theorem Sub.block_subspace_eq_map_product {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.is_unit_of_specialized_block_matrix v U = (Sub.wei_100 U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.is_unit_of_specialized_block_matrix, Sub.finset_sup_val, Finset.sup_univ_eq_iSup]
  exact MatrixSubspaces_1.isup_column_images_eq_product_map v U
theorem Sub.mem_span_algebra_map {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.is_unit_of_specialized_block_matrix v U).map p = Sub.is_unit_of_specialized_block_matrix (p * v) U := by
  rw [block_subspace_eq_map_product, block_subspace_eq_map_product]
  exact ring_map_comp_compatible p _ _

private theorem Sub.map_coordinate_submodule {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.wei_100 U).map t = Sub.is_unit_of_specialized_block_matrix (Matrix.of fun r j => t r ((), j)) U := by
  rw [block_subspace_eq_map_product]; rfl
end int_102

theorem Fin_101.column_gradient_estimate {R : Type} [CommRing R] {M : Fin_101.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (int_102.Sub.is_unit_of_specialized_block_matrix v U : M.Sub ρ) = ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (U i) := by
  rw [int_102.Sub.block_subspace_eq_map_product]
  exact (Fin_101.isup_column_images_eq_product_map v U).symm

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
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open FiniteMatrix_2 in
private theorem SubmoduleExpr.exists_term_elim_top {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) : ∃ d : FiniteMatrixPresentation R (Option A) ι,
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [SubmoduleExpr.eval, FiniteMatrixPresentation.eval_gen]⟩
  | bot ι => exact ⟨.box_parametrization_bot ι, fun M U => by simp [SubmoduleExpr.eval, FiniteMatrixPresentation.eval_box_bot]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.presentation_condition_combine 1 d', fun M U => by simp [SubmoduleExpr.eval, FiniteMatrixPresentation.eval_combine_eq_inf, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.ana_100 d', fun M U => by simp [SubmoduleExpr.eval, FiniteMatrixPresentation.eval_sup, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [SubmoduleExpr.eval, FiniteMatrixPresentation.ring_expr_eval_map, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(FiniteMatrixPresentation.pow none _).presentation_condition_combine t d, fun M U => by
      simp [SubmoduleExpr.eval, FiniteMatrixPresentation.eval_combine_eq_inf, FiniteMatrixPresentation.eval_presentation_pow, hd]⟩

open FiniteMatrix_2 in
private theorem MatrixExpression.exists_term_elim_top {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) : ∃ d : FiniteMatrixPresentation R A ι, d.matrix_row_condition ∧
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, FiniteMatrixPresentation.generator_matrix_row_condition a, fun M U => by simp [MatrixExpression.eval, FiniteMatrixPresentation.eval_gen]⟩
  | sum_index_submodule _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.sum_index_submodule d', o.sum_index_submodule o', fun M U => by simp [MatrixExpression.eval, FiniteMatrixPresentation.eval_sum_index_submodule, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (row_condition_iff_surjective.1 ht), fun M U => by
      simp [MatrixExpression.eval, FiniteMatrixPresentation.ring_expr_eval_map, hd]⟩
  | presentation_condition_combine t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.presentation_condition_combine t d', o.presentation_condition_combine t o', fun M U => by
      simp [MatrixExpression.eval, FiniteMatrixPresentation.eval_combine_eq_inf, hd, hd']⟩

theorem SubmoduleExpr.exists_invertible_matrix_of_composition {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        w.eval U = (int_102.Sub.wei_100 (fun j => (a j).elim ⊤ U) ⊓ int_102.Sub.exi_108 k ⊥).map p := by
  obtain ⟨d, hd⟩ := SubmoduleExpr.exists_term_elim_top.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := FiniteMatrix_2.FiniteMatrixPresentation.exists_finite_matrix_presentation.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem MatrixExpression.exists_invertible_matrix_of_composition {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      matrix_row_condition (Matrix.fromRows k p) ∧ ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        e.eval U = (int_102.Sub.wei_100 (fun j => U (a j)) ⊓ int_102.Sub.exi_108 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := MatrixExpression.exists_term_elim_top.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := FiniteMatrix_2.FiniteMatrixPresentation.exists_finite_matrix_presentation.{u} d
  exact ⟨n, m, a, k, p, row_condition_iff_surjective.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem SubmoduleExpr.exists_unit_subobject_bound {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : Fin_101.{u} R) (U : A → M.Sub Unit), Fin_101.eta_100 (M := M) (w.eval U) =
        Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => (a j).elim ⊤ U) -
          Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := SubmoduleExpr.exists_invertible_matrix_of_composition.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toint_102 U, FiniteMatrix_2.map_bottom_twice, int_102.Sub.map_coordinate_submodule, int_102.Sub.map_coordinate_submodule]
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

private theorem controlled_product_pair_estimate {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ b) (a' ⊓ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.controlled_product_inf_le_1 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), Con_101.controlled_product_inf_le_1 a a' b]
private theorem controlled_product_sum_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ b) (a' ⊔ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.join_contraction b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), Con_101.join_contraction a a' b]

theorem SubmoduleExpr.controlled_indicator_product {ι : Type} [Fintype ι] (w : SubmoduleExpr R A ι) : ∃ (l : List A), ∀ (M : Fin_101.{u} R)
    (U V : A → M.Sub Unit), Con_101.is_term_conditional_prod (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => Con_101.is_term_conditional_prod (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [SubmoduleExpr.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [SubmoduleExpr.eval, Con_101.controlled_product_self]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (controlled_product_pair_estimate _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (controlled_product_sum_bound _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (Fin_101.controlled_product_with_indicator_map_le_1 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (Fin_101.controlled_product_map_le t _ _).trans (hl M U V)⟩
theorem exists_integer_polynomial_span_multiple {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : int_102.{u} ℚ) (U : κ → M.Sub Unit), int_102.Sub.is_unit_of_specialized_block_matrix v U = int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [int_102.Sub.homogeneous_gradient_estimate, int_102.Sub.homogeneous_gradient_estimate, ← int_102.Sub.map_unit_smul hd]
  congr 1; ext j u; simp [hz]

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
  | sum_index_submodule _ _ h h' => exact N.sum_index_mem _ h _ h'
  | map t ht _ h => exact map_mem_of_row_condition N ht h
  | presentation_condition_combine t _ _ h h' => exact N.inf_matrix_preimage t _ h _ h'
theorem matrix_image_mem {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (wed_100 : matrix_row_condition v)
    {U : κ → N.toint_102.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : int_102.Sub.is_unit_of_specialized_block_matrix v U ∈ N.L ρ := by
  rw [int_102.Sub.block_subspace_eq_map_product]
  refine map_mem_of_row_condition N ?_ (indexed_comap_inf_mem hU)
  obtain ⟨s, hs⟩ := wed_100
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def GeneralPosition_1 (U : A → N.toint_102.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : MatrixExpression R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end CommensurableSublatticeFamily

theorem MatrixExpression.exists_compatible_matrix_rows {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      matrix_row_condition v ∧ matrix_row_condition v' ∧ ∀ (N : CommensurableSublatticeFamily.{u} R) (U : A → N.toint_102.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.compact_chart_density_gluing (e.eval U) = N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U (a j)) - N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := MatrixExpression.exists_invertible_matrix_of_composition.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.exists_independent_test_columns, ho.compare_local_measure_profiles.exists_independent_test_columns, fun N U hU => ?_⟩
  have hS := CommensurableSublatticeFamily.matrix_image_mem N ho.exists_independent_test_columns fun j => hU (a j)
  rw [← int_102.Sub.map_coordinate_submodule] at hS
  rw [h N.toint_102 U, FiniteMatrix_2.chart_gluing_of_row_map N _ k p hS, int_102.Sub.map_coordinate_submodule,
    int_102.Sub.map_coordinate_submodule]
theorem MatrixExpression.matrix_relation_of_equal_tests (N N' : CommensurableSublatticeFamily.{u} R) (U : A → N.toint_102.Sub Unit) (U' : A → N'.toint_102.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), matrix_row_condition v →
      N'.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U' (a j)) = c * N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : MatrixExpression R A ι) : N'.compact_chart_density_gluing (e.eval U') = c * N.compact_chart_density_gluing (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : MatrixExpression R A ι, N'.compact_chart_density_gluing (f.eval U') = c * N.compact_chart_density_gluing (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', wed_100, hv', hf⟩ := MatrixExpression.exists_compatible_matrix_rows.{u} f
    rw [hf N U hU, hf N' U' hU', h v a wed_100, h v' a hv', mul_sub]
  have r : ∀ (N : CommensurableSublatticeFamily.{u} R) (V : A → N.toint_102.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.compact_chart_density_gluing (e.eval V) - N.compact_chart_density_gluing ((MatrixExpression.presentation_condition_combine 1 e e').eval V)) := fun N V hV => by
    simp only [MatrixExpression.eval, int_102.Sub.comap_valuation_eq_one_iff_3]
    exact CommensurableSublatticeFamily.rel_eq_of_real ⟨_, N.eval_mem_of_sup_inf_closed hV e⟩ ⟨_, N.eval_mem_of_sup_inf_closed hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end Ari_102
