module

public import P.Core_M84332
public import P.WittCoordinateLift_M41727

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

def matrix_list_prod_bound {α : Type} : BoundedLatticePairs α → ℕ
  | .atom _ => 1
  | .sup x y => matrix_list_prod_bound x + matrix_list_prod_bound y
  | .inf x y => matrix_list_prod_bound x + matrix_list_prod_bound y
theorem list_prod_bound_map {α β : Type} (f : α → β) (x : BoundedLatticePairs α) : matrix_list_prod_bound (x.map f) = matrix_list_prod_bound x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem one_le_list_prod_bound (x : BoundedLatticePairs α) : 1 ≤ matrix_list_prod_bound x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem exists_atom_of_prime {q : α → Prop} {x : BoundedLatticePairs α} (hx : x.box_parametrization_principle q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem controlled_product_sum_bound (a a' b b' : L) : Con_101.is_term_conditional_prod (a ⊔ b) (a' ⊔ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.join_contraction b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), Con_101.join_contraction a a' b]

private theorem controlled_product_pair_estimate (a a' b b' : L) : Con_101.is_term_conditional_prod (a ⊓ b) (a' ⊓ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.controlled_product_inf_le_1 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), Con_101.controlled_product_inf_le_1 a a' b]

private theorem residue_weight_estimate (a a' b b' : L) :
    |Con_101.rel a b - Con_101.rel a' b'| ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  rw [Con_101.derivation_correction_formula, Con_101.derivation_correction_formula, abs_le]
  constructor <;> linarith [Con_101.rel_triangle_1 a a' b, Con_101.rel_triangle_1 a' b' b, Con_101.rel_triangle_1 a' a b',
    Con_101.rel_triangle_1 a b b', Con_101.rel_nonneg a a', Con_101.rel_nonneg a' a, Con_101.rel_nonneg b b',
    Con_101.rel_nonneg b' b]

private theorem join_transport_error_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : Con_101.is_term_conditional_prod (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [Con_101.sym_101 S S', Con_101.sym_101 (f S) (f S')]

theorem evaluation_order_of_bounds (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ Con_101.is_term_conditional_prod (f (x.eval s)) (x.eval b) ≤ (5 * matrix_list_prod_bound x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_atom_of_prime hx
    exact (Con_101.controlled_product_nonneg_1 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [matrix_list_prod_bound]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨homogeneous_relation_matrix, has_deriv_at_linear_exp_action⟩ := ih hx.1
    obtain ⟨my, exists_gl_of_dyadic_inverse⟩ := ih' hx.2
    refine ⟨⟨homogeneous_relation_matrix.1.trans le_sup_left, sup_le homogeneous_relation_matrix.2 my.2⟩, ?_⟩
    have h₁ := join_transport_error_le inf len homogeneous_relation_matrix my
    have h₂ := controlled_product_sum_bound (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := Con_101.symm_rel_triangle (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [BoundedLatticePairs.eval, matrix_list_prod_bound]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨homogeneous_relation_matrix, has_deriv_at_linear_exp_action⟩ := ih hx.1
    obtain ⟨my, exists_gl_of_dyadic_inverse⟩ := ih' hx.2
    refine ⟨⟨le_inf homogeneous_relation_matrix.1 my.1, inf_le_left.trans homogeneous_relation_matrix.2⟩, ?_⟩
    have h₂ := controlled_product_pair_estimate (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [BoundedLatticePairs.eval, matrix_list_prod_bound, inf _ _ my.1]
    push_cast
    linarith

theorem lattice_evaluation_error_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e)
    (hy : y.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e) :
    |Con_101.rel (x.eval s) (y.eval s) - Con_101.rel (x.eval b) (y.eval b)| ≤ 5 * (matrix_list_prod_bound x + matrix_list_prod_bound y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_atom_of_prime hx
    exact (Con_101.controlled_product_nonneg_1 ..).trans ha
  obtain ⟨homogeneous_relation_matrix, has_deriv_at_linear_exp_action⟩ := evaluation_order_of_bounds inf len hx
  obtain ⟨my, exists_gl_of_dyadic_inverse⟩ := evaluation_order_of_bounds inf len hy
  have e₁ := abs_le.1 (len _ homogeneous_relation_matrix.1 homogeneous_relation_matrix.2)
  have e₂ := abs_le.1 (len _ (le_inf homogeneous_relation_matrix.1 my.1) (inf_le_left.trans homogeneous_relation_matrix.2))
  have e₃ := abs_le.1 (residue_weight_estimate (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [Con_101.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end Ari_102.Pri_101.prime_power_bound_condition
