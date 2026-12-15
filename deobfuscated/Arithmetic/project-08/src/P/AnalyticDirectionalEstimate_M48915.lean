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
variable (U : A → M.Sub Unit)

theorem polynomial_evaluation_closed {d : FiniteMatrixPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction_1 M.W d.k x = 0 ∧ arithmeticAction_1 M.W d.p x = y := by
  simp only [eval, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_weighted_product_iff, mem_matrix_preimage_iff, action_select_eq_comp, mem_bot_of_empty_variables, and_assoc]
  rfl

private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [polynomial_evaluation_closed, gen, zero_matrix_action, one_matrix_action]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_box_bot : (box_parametrization_bot ι).eval U = ⊥ := map_zero_matrix _

theorem eval_presentation_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [polynomial_evaluation_closed, pow, zero_matrix_action, one_matrix_action, aeval_mem_submodule_pow]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem ring_expr_eval_map (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.ring_map_comp_compatible ..).symm

theorem eval_sup (d d' : FiniteMatrixPresentation R A ι) : (d.ana_100 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_adjoin_inv_iff_mul_pow_mem, polynomial_evaluation_closed, ana_100, matrix_action_from_blocks, arithmetic_action_from_cols, zero_matrix_action, zero_add, add_zero, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem eval_sum_index_submodule (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) : (d.sum_index_submodule d').eval U = (d.eval U).sum_index_submodule (d'.eval U) :=
  Sub.ext fun y => by
    simp only [mem_sum_index_submodule_iff, polynomial_evaluation_closed, sum_index_submodule, matrix_action_from_blocks, zero_matrix_action, zero_add, add_zero, sum_elim_eq_zero_iff]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_combine_eq_inf (t : Matrix κ ι R) (d : FiniteMatrixPresentation R A ι) (d' : FiniteMatrixPresentation R A κ) :
    (d.presentation_condition_combine t d').eval U = d.eval U ⊓ (d'.eval U).exi_108 t := Sub.ext fun y => by
  simp only [mem_inf_iff_1, mem_matrix_preimage_iff, polynomial_evaluation_closed, presentation_condition_combine, arithmetic_action_from_rows, matrix_action_from_blocks, arithmetic_action_from_cols, zero_matrix_action, arithmetic_action_neg_1,
    matrix_mul_action_eq_comp_apply, zero_add, add_zero, sum_elim_eq_zero_iff, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section matrix_row_condition
theorem generator_matrix_row_condition (a : A) : (gen a : FiniteMatrixPresentation R A Unit).matrix_row_condition := fun _ z => ⟨z, funext Empty.rec, one_matrix_action z⟩

omit [Fintype κ] in
theorem matrix_row_condition.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction_1 R t)) {d : FiniteMatrixPresentation R A ι} (h : d.matrix_row_condition) :
    (d.map t).matrix_row_condition := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, matrix_mul_action_eq_comp_apply ..⟩

omit [Fintype ι] [Fintype κ] in
theorem matrix_row_condition.sum_index_submodule {d : FiniteMatrixPresentation R A ι} {d' : FiniteMatrixPresentation R A κ} (h : d.matrix_row_condition) (h' : d'.matrix_row_condition) : (d.sum_index_submodule d').matrix_row_condition := by
  change ∀ y z, ∃ x, arithmeticAction_1 R (fromBlocks d.k 0 0 d'.k) x = y ∧ arithmeticAction_1 R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [matrix_action_from_blocks, zero_matrix_action, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem matrix_row_condition.presentation_condition_combine (t : Matrix κ ι R) {d : FiniteMatrixPresentation R A ι} {d' : FiniteMatrixPresentation R A κ} (h : d.matrix_row_condition) (h' : d'.matrix_row_condition) :
    (d.presentation_condition_combine t d').matrix_row_condition := by
  change ∀ y z, ∃ x, arithmeticAction_1 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    arithmeticAction_1 R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [arithmetic_action_from_rows, matrix_action_from_blocks, arithmetic_action_from_cols, zero_matrix_action, arithmetic_action_neg_1, matrix_mul_action_eq_comp_apply, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (arithmeticAction_1 R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end matrix_row_condition

theorem exists_finite_matrix_presentation (d : FiniteMatrixPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.matrix_row_condition → Function.Surjective (arithmeticAction_1 R (fromRows k p))) ∧ ∀ (M : int_102.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.wei_100 (fun j => U (a j)) ⊓ exi_108 k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [arithmetic_action_from_rows, arithmetic_action_submatrix, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [polynomial_evaluation_closed, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_weighted_product_iff, mem_matrix_preimage_iff, arithmetic_action_submatrix, mem_bot_of_empty_variables, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end FiniteMatrixPresentation

theorem chart_gluing_of_row_map {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toint_102.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.compact_chart_density_gluing ((S ⊓ exi_108 k ⊥).map p) = N.compact_chart_density_gluing (S.map (fromRows k p)) - N.compact_chart_density_gluing (S.map k) := by
  classical
  have split := CommensurableSublatticeFamily.split_matrix_decomposition (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).exi_108 (fromRows 0 1) = (S ⊓ exi_108 k ⊥).map p := Sub.ext fun y => by
    simp only [mem_matrix_preimage_iff, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_bot_of_empty_variables, arithmetic_action_from_rows, zero_matrix_action, one_matrix_action, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.ring_map_comp_compatible, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem map_bottom_twice {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    Fin_101.eta_100 ((S ⊓ exi_108 k ⊥).map p : M.Sub ι) =
      Fin_101.eta_100 (S.map (fromRows k p) : M.Sub _) - Fin_101.eta_100 (S.map k : M.Sub κ) := by
  have kernel : exi_108 (fromRows k p) (⊥ : M.Sub _) = exi_108 k ⊥ ⊓ exi_108 p ⊥ := Sub.ext fun x => by
    simp [arithmetic_action_from_rows, funext_iff]
  have h₁ := Fin_101.weight_eq_map_add_inf_ker k S
  have h₂ := Fin_101.weight_eq_map_add_inf_ker (fromRows k p) S
  have h₃ := Fin_101.weight_eq_map_add_inf_ker p (S ⊓ exi_108 k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end Ari_102.FiniteMatrix_2
