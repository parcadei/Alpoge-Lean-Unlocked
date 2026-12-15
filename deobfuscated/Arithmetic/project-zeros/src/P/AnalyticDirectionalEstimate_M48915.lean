module
public import P.Core_M84332
import P.MemBotOfEmptyVariables_M47759

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102.FiniteMatrix_2
open int_102 int_102.Sub
universe u

structure FiniteMatrixPresentation (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [h_arg_6353 : Fintype ν]
  [h_arg_3307 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FiniteMatrixPresentation.h_arg_6353 FiniteMatrixPresentation.h_arg_3307

namespace FiniteMatrixPresentation
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : int_102.{u} R}

def eval (d : FiniteMatrixPresentation R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.wei_100 fun j => U (d.a j)).exi_108 (complexity_select_option R Prod.snd) ⊓ exi_108 d.k ⊥).map d.p

def matrix_row_condition (d : FiniteMatrixPresentation R A ι) : Prop := ∀ y z, ∃ x, arithmeticAction_1 R d.k x = y ∧ arithmeticAction_1 R d.p x = z

def gen (a : A) : FiniteMatrixPresentation R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def box_parametrization_bot (ι : Type) : FiniteMatrixPresentation R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : FiniteMatrixPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) : FiniteMatrixPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def ana_100 (d d' : FiniteMatrixPresentation R A ι) : FiniteMatrixPresentation R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def sum_index_submodule (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) : FiniteMatrixPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def presentation_condition_combine (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) : FiniteMatrixPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem polynomial_evaluation_closed {d : FiniteMatrixPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction_1 M.W d.k x = 0 ∧ arithmeticAction_1 M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.mem_weighted_product_iff.1 (Sub.mem_selection_preimage_iff.1 hU), Sub.mem_bot_of_empty_variables.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.mem_selection_preimage_iff.2 (Sub.mem_weighted_product_iff.2 hU), Sub.mem_bot_of_empty_variables.2 hk⟩, rfl⟩

theorem eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [polynomial_evaluation_closed]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, zero_matrix_action y, one_matrix_action y⟩⟩
  have one : arithmeticAction_1 M.W (gen a).p x = x := one_matrix_action (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem eval_box_bot : (box_parametrization_bot ι).eval U = ⊥ := Sub.ext fun y => by
  rw [polynomial_evaluation_closed, Sub.mem_bot_of_empty_variables]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ zero_matrix_action x, fun e => ⟨0, nofun, zero_matrix_action _, e ▸ zero_matrix_action _⟩⟩

theorem eval_presentation_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [polynomial_evaluation_closed, Sub.aeval_mem_submodule_pow]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, zero_matrix_action y, one_matrix_action y⟩⟩
  rw [← e, show arithmeticAction_1 M.W (pow a ι).p x = x from one_matrix_action x]; exact hx

theorem ring_expr_eval_map (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.ring_map_comp_compatible t d.p _).symm

theorem eval_sup (d d' : FiniteMatrixPresentation R A ι) : (d.ana_100 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [polynomial_evaluation_closed, Sub.mem_adjoin_inv_iff_mul_pow_mem, FiniteMatrixPresentation.ana_100, matrix_action_from_blocks, arithmetic_action_from_cols, zero_matrix_action, add_zero, zero_add,
    sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem eval_sum_index_submodule (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) : (d.sum_index_submodule d').eval U = (d.eval U).sum_index_submodule (d'.eval U) := Sub.ext fun y => by
  simp only [polynomial_evaluation_closed, Sub.mem_sum_index_submodule_iff, FiniteMatrixPresentation.sum_index_submodule, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem eval_combine_eq_inf (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) :
    (d.presentation_condition_combine t d').eval U = d.eval U ⊓ (d'.eval U).exi_108 t := Sub.ext fun y => by
  simp only [Sub.mem_inf_iff_1, Sub.mem_matrix_preimage_iff, polynomial_evaluation_closed, FiniteMatrixPresentation.presentation_condition_combine, arithmetic_action_from_rows, matrix_action_from_blocks, arithmetic_action_from_cols,
    zero_matrix_action, add_zero, zero_add, sum_elim_eq_zero_iff, arithmetic_action_neg_1, matrix_mul_action_eq_comp_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section matrix_row_condition
theorem generator_matrix_row_condition (a : A) : (gen a : FiniteMatrixPresentation R A Unit).matrix_row_condition := fun _ z => ⟨z, funext nofun, one_matrix_action z⟩

omit [Fintype κ] in
theorem matrix_row_condition.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction_1 R t)) {d : FiniteMatrixPresentation R A ι} (h : d.matrix_row_condition) :
    (d.map t).matrix_row_condition := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (matrix_mul_action_eq_comp_apply t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem matrix_row_condition.sum_index_submodule {d : FiniteMatrixPresentation R A ι} {d' : FiniteMatrixPresentation R A κ} (h : d.matrix_row_condition) (h' : d'.matrix_row_condition) : (d.sum_index_submodule d').matrix_row_condition := by
  unfold FiniteMatrixPresentation.matrix_row_condition FiniteMatrixPresentation.sum_index_submodule
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [matrix_action_from_blocks, hx, hx', e, e']

theorem matrix_row_condition.presentation_condition_combine (t : Matrix κ ι R) {d : FiniteMatrixPresentation R A ι} {d' : FiniteMatrixPresentation R A κ} (h : d.matrix_row_condition) (h' : d'.matrix_row_condition) :
    (d.presentation_condition_combine t d').matrix_row_condition := by
  unfold FiniteMatrixPresentation.matrix_row_condition FiniteMatrixPresentation.presentation_condition_combine
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (arithmeticAction_1 R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [arithmetic_action_from_rows, matrix_action_from_blocks, arithmetic_action_from_cols, arithmetic_action_neg_1, matrix_mul_action_eq_comp_apply, hx, hx', e, e']
  · simp [arithmetic_action_from_cols, e]
end matrix_row_condition

theorem exists_finite_matrix_presentation (d : FiniteMatrixPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.matrix_row_condition → Function.Surjective (arithmeticAction_1 R (fromRows k p))) ∧ ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.wei_100 (fun j => U (a j)) ⊓ exi_108 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [arithmetic_action_from_rows, arithmetic_action_submatrix, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [polynomial_evaluation_closed, Sub.variable_pow_eq_sum_iff_map]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.mem_weighted_product_iff.2 fun j => hx _, Sub.mem_bot_of_empty_variables.2 ?_⟩, ?_⟩
      · ext i
        simp [arithmetic_action_submatrix, Function.comp_def, hk]
      · simp [arithmetic_action_submatrix, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (arithmetic_action_submatrix d.p id E x).symm⟩
      · have := Sub.mem_weighted_product_iff.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [arithmetic_action_submatrix] using congrFun (Sub.mem_bot_of_empty_variables.1 (Sub.mem_matrix_preimage_iff.1 hk)) (f i)
end FiniteMatrixPresentation

theorem chart_gluing_of_row_map {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toint_102.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.compact_chart_density_gluing ((S ⊓ exi_108 k ⊥).map p) = N.compact_chart_density_gluing (S.map (fromRows k p)) - N.compact_chart_density_gluing (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).exi_108 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ exi_108 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [arithmetic_action_from_rows, arithmetic_action_from_rows, zero_matrix_action, one_matrix_action] at e
      exact ⟨x, ⟨hx, Sub.mem_bot_of_empty_variables.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [arithmetic_action_from_rows, arithmetic_action_from_rows, zero_matrix_action, one_matrix_action, ← e, Sub.mem_bot_of_empty_variables.1 (Sub.mem_matrix_preimage_iff.1 hk)]
  have key := N.split_matrix_decomposition (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.ring_map_comp_compatible, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem map_bottom_twice {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    Fin_101.eta_100 ((S ⊓ exi_108 k ⊥).map p : M.Sub ι) =
      Fin_101.eta_100 (S.map (fromRows k p) : M.Sub _) - Fin_101.eta_100 (S.map k : M.Sub κ) := by
  have e₁ := Fin_101.weight_eq_map_add_inf_ker k S
  have e₂ := Fin_101.weight_eq_map_add_inf_ker (fromRows k p) S
  have e₃ := Fin_101.weight_eq_map_add_inf_ker p (S ⊓ exi_108 k ⊥)
  have : S ⊓ exi_108 k ⊥ ⊓ exi_108 p ⊥ = S ⊓ exi_108 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.mem_inf_iff_1, Sub.mem_matrix_preimage_iff, Sub.mem_bot_of_empty_variables, arithmetic_action_from_rows, FiniteMatrixPresentation.sum_elim_eq_zero_iff, and_assoc]
  rw [this] at e₃
  linarith

end Ari_102.FiniteMatrix_2
