module
public import P.IntegralPolynomialBound_M01553

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace computable_polynomial_threshold

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem nat_rec_mul_eq_factorial (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq nat_rec_mul_eq_factorial

theorem primrec_polynomial_height (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => integer_polynomial_height_1 (f a) (g a) :=
  Primrec.nat_mul.comp (primrec_factorial_1.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (primrec_pow.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem primrec_polynomial_operation_2 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => polynomial_height_complexity_bound (f a) (g a) (h a) :=
  primrec_pow.comp (Primrec.nat_mul.comp (primrec_polynomial_height hf hg) hg) hh

theorem primrec_polynomial_degree_bound_3 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => two_parameter_polynomial_degree_bound (f a) (g a) :=
  primrec_pow.comp (Primrec.succ.comp hf) (primrec_pow.comp (Primrec.succ.comp hf) hg)

theorem primrec_polynomial_construction (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => polynomial_degree_cutoff (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (primrec_polynomial_degree_bound_3 (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end computable_polynomial_threshold

open computable_polynomial_threshold in
theorem polynomial_threshold_computable : computable_polynomial_threshold := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (primrec_polynomial_operation_2 hr hH (Primrec.const 2)) (primrec_polynomial_degree_bound_3 hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (primrec_polynomial_operation_2 hr hH hk) (primrec_polynomial_degree_bound_3 hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (primrec_polynomial_construction hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
