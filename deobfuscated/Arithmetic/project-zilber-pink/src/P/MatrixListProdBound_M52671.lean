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
  induction x <;> simp_all [matrix_list_prod_bound, BoundedLatticePairs.map, BoundedLatticePairs.is_homogeneous_bind_bihomogeneous]

variable {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem one_le_list_prod_bound (x : BoundedLatticePairs α) : 1 ≤ matrix_list_prod_bound x := by
  induction x <;> simp only [matrix_list_prod_bound] <;> omega

private theorem controlled_product_sum_bound (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ b) (a' ⊔ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.join_contraction b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), Con_101.join_contraction a a' b]

private theorem controlled_product_pair_estimate (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ b) (a' ⊓ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.controlled_product_inf_le_1 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), Con_101.controlled_product_inf_le_1 a a' b]

private theorem residue_weight_estimate (a a' b b' : L) :
    |Con_101.rel a b - Con_101.rel a' b'| ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  rw [abs_le, Con_101.derivation_correction_formula, Con_101.derivation_correction_formula]
  constructor <;> linarith [Con_101.rel_triangle_1 a a' b, Con_101.rel_triangle_1 a' b' b,
    Con_101.rel_triangle_1 a' a b', Con_101.rel_triangle_1 a b b', Con_101.rel_nonneg a a',
    Con_101.rel_nonneg a' a, Con_101.rel_nonneg b b', Con_101.rel_nonneg b' b]

private theorem join_transport_error_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    Con_101.is_term_conditional_prod (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, h_loc_12522, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := Con_101.sym_101 (f S) (f S')
  have m₂ := Con_101.sym_101 S S'
  rw [← inf S S' h_loc_12522] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO h_loc_12522) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ h_loc_12522 hM')
  linarith

private theorem nonneg_of_box_bound {x : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (Con_101.controlled_product_nonneg_1 _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem evaluation_order_of_bounds (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      Con_101.is_term_conditional_prod (f (x.eval s)) (x.eval b) ≤ (5 * matrix_list_prod_bound x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [BoundedLatticePairs.eval, matrix_list_prod_bound]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, has_deriv_at_linear_exp_action⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, exists_gl_of_dyadic_inverse⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [BoundedLatticePairs.eval, matrix_list_prod_bound]; push_cast
    linarith [join_transport_error_le inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, controlled_product_sum_bound (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), Con_101.symm_rel_triangle (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, has_deriv_at_linear_exp_action⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, exists_gl_of_dyadic_inverse⟩ := ihy hx.2
    have := controlled_product_pair_estimate (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := nonneg_of_box_bound hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [BoundedLatticePairs.eval, matrix_list_prod_bound]; rw [inf _ _ hY]; push_cast; linarith

theorem lattice_evaluation_error_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e)
    (hy : y.box_parametrization_principle fun a => (O ≤ s a ∧ s a ≤ M) ∧ Con_101.is_term_conditional_prod (f (s a)) (b a) ≤ e) :
    |Con_101.rel (x.eval s) (y.eval s) - Con_101.rel (x.eval b) (y.eval b)| ≤
      5 * (matrix_list_prod_bound x + matrix_list_prod_bound y) * e := by
  obtain ⟨⟨hX, hX'⟩, has_deriv_at_linear_exp_action⟩ := evaluation_order_of_bounds inf len hx
  obtain ⟨⟨hY, hY'⟩, exists_gl_of_dyadic_inverse⟩ := evaluation_order_of_bounds inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (residue_weight_estimate (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := nonneg_of_box_bound hx
  rw [abs_le]; unfold Con_101.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end Ari_102.Pri_101.prime_power_bound_condition
