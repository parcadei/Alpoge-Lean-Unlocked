module
public import P.ValuationExtensionIntegralityCondition_M88777

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def succ_mul_self (N : ℕ) : ℕ := (N + 1) * N

theorem le_primrec_bound (N : ℕ) : N ≤ succ_mul_self N := by
  unfold succ_mul_self
  nlinarith

theorem le_iterate_growth (S N : ℕ) : N ≤ succ_mul_self^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (le_primrec_bound N).trans (ih _)

theorem polynomial_bound_eq_iterate (S N : ℕ) : recursive_quadratic_bound S N = succ_mul_self^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [recursive_quadratic_bound, ih, Function.iterate_succ_apply]
    exact max_eq_right ((le_primrec_bound N).trans (le_iterate_growth S _))

theorem iterate_mul_one (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrec_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => iterate_mul_one p.1 p.2

def nat_pair_step (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem iterate_factorial_step (n : ℕ) : nat_pair_step^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, nat_pair_step, Nat.factorial_succ]

theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have exists_square_parameter_configuration : Primrec nat_pair_step :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (nat_pair_step^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (exists_square_parameter_configuration.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [iterate_factorial_step]

theorem pair_computable : computable_pair := by
  refine ⟨?_, ?_, ?_⟩
  · have exists_square_parameter_configuration : Primrec succ_mul_self := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => succ_mul_self^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (exists_square_parameter_configuration.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (polynomial_bound_eq_iterate p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => growth_index_bound p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrec_pow.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => factorial_mul_height_pow_sum a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (primrec_factorial_1.comp hsum) (primrec_pow.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
