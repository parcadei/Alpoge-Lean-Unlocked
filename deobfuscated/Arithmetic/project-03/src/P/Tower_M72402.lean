import P.NatPowLePowOfLe_M74068

namespace w_arith.Roth_1.Subspace_1

namespace SzpiroConjecture_1

variable {α : Type} [Primcodable α]

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrec_factorial_1 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_pow.comp hf hg

theorem norm_group_error_le {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  primrec_factorial_1.comp hf

theorem tower_1 (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => AbcStatement_1.tower_1 h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [AbcStatement_1.tower_1]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [AbcStatement_1.tower_1]

end SzpiroConjecture_1

open SzpiroConjecture_1 in
theorem primrec_skolem_explicit : Primrec₂ skolemExplicit_1 := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have exists_symplectic_action_with_shift := add N (c 1)
  have FreeGradedGenerators := add M (c 1)
  have F := norm_group_error_le N
  have constraint_indicator_product := add F (c 1)
  have P := norm_group_error_le (pow (mul (c 2) F) constraint_indicator_product)
  have R := mul (mul (mul (pow N (c 2)) (pow FreeGradedGenerators P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow FreeGradedGenerators N)) N))
  have W := pow (c 2) (pow (c 2) (tower_1 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P FreeGradedGenerators)) (mul N R))
    (mul (mul exists_symplectic_action_with_shift (mul constraint_indicator_product (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul exists_symplectic_action_with_shift (mul constraint_indicator_product W)) S) R) (c 1)
  have B := add (add (mul exists_symplectic_action_with_shift (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [skolemExplicit_1])

theorem computable_skolem_explicit : Computable₂ skolemExplicit_1 :=
  primrec_skolem_explicit.to_comp

end w_arith.Roth_1.Subspace_1
