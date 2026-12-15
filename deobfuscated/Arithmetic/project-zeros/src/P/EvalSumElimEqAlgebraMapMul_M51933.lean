module

public import P.SumTransferNormEqAdd_M41265

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.Moc_101
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def polynomial_direction_condition_1 (e : Moc_101 A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, exists_bounded_eliminant_of_invariant_family (x = n ω p) * c ω p

theorem polynomial_direction_condition_1.self (e : Moc_101 A) : e.polynomial_direction_condition_1 (fun _ y => y) e.T :=
  fun ω x => (sum_indicator_mul_eq x (e.T ω)).symm

def polynomial_matrix_induction_step (e : Moc_101 A) (f : Moc_101 B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem pair_norm_sum (e : Moc_101 A) (f : Moc_101 B) (x y) :
    (e.mul f).norm_sum_le_homogeneous_card (polynomial_matrix_induction_step e f x y) = e.norm_sum_le_homogeneous_card x + f.norm_sum_le_homogeneous_card y :=
  product_family_value e f _

theorem polynomial_direction_condition_1.mul {e : Moc_101 A} {f : Moc_101 B} {n c n' c'} (h : e.polynomial_direction_condition_1 (P := P) n c)
    (h' : f.polynomial_direction_condition_1 (P := P') n' c') :
    (e.mul f).polynomial_direction_condition_1 (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => polynomial_matrix_induction_step e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← indicator_and]
  exact congrArg (· * _) (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem polynomial_direction_condition_1.eval_sum_elim_eq_algebra_map_mul [Fintype ι] {a : ι → Moc_101 A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).polynomial_direction_condition_1 (P := P i) (n i) (c i)) :
    (eval_sum_elim_eq_algebra_map_mul a).polynomial_direction_condition_1 (P := fun ω => P ω.1 ω.2) (fun ω p => exists_map_of_aeval_eq_zero_iff a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (transfer_sum_apply a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_indicator_eq _ _)

theorem polynomial_direction_condition_1.exists_column_choice_for_det_product {e e' : Moc_101 A} {m n c} (h : e.polynomial_direction_condition_1 (P := P) m c) (h' : e'.polynomial_direction_condition_1 n c)
    (dif_105 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.norm_sum_le_homogeneous_card (m ω p) ≤ e'.norm_sum_le_homogeneous_card (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (dif_105 l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, block_kernel_compatibility e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.transfer_of_finite_expansion n c h' (block_kernel_compatible_forall e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (indicator_ne_zero_iff.1 hK) ▸ hw ω p

end Ari_102.FiniteConfigurations.Moc_101
