module

public import P.WeierstrassGrowthBound_M56327

@[expose] public section

namespace Corollaries_1

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem factorial_eq_natural_recursion (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem primrec_factorial_1 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (factorial_eq_natural_recursion n).symm

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_pointwise_max {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_factorial_1 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_factorial_1.to_comp.comp hf

private theorem computable_succ {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computable_nat_add_3 hf (Computable.const 1)

private theorem computable_iteration_bound : Computable iteration_bound :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_polynomial_part_pow (com_126 (Computable.const 2) (computable_succ Computable.id))
      (computable_polynomial_part_pow (Computable.const 2) (computable_succ Computable.id))

private theorem computable_curve_difference : Computable₂ differential_order_bound := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computable_succ Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computable_succ Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computable_polynomial_part_pow hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    com_126 (com_126 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    com_126 (com_126 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computable_nat_add_3
      (computable_nat_add_3
        (com_126 (Computable.const 3)
          (computable_nat_add_3 (computable_succ hA) (hsq hA)))
        (Computable.const 6))
      (com_126 (Computable.const _) (computable_polynomial_part_pow hQ hE))
  exact computable_polynomial_part_pow (Computable.const 3) hB

private theorem computable_curve_difference_bound : Computable₂ derivative_index := by
  have hL : Computable fun p : ℕ × ℕ => differential_order_bound differential_threshold p.2 :=
    computable_curve_difference.comp (Computable.const differential_threshold) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => derived_differential_bound iteration_bound p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * iteration_bound p.2 from
      com_126 (Computable.const _) (computable_iteration_bound.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (differential_order_bound differential_threshold p.2 * (6 * (differential_threshold + 1) * (p.2 + 1)) ^ p.1)
        (derived_differential_bound iteration_bound p.2 * (p.2 + 4) ^ p.1) :=
    com_126 (computable_factorial_1 Computable.fst)
      (computable_pointwise_max
        (com_126 hL
          (computable_polynomial_part_pow
            (com_126 (Computable.const _) (computable_succ Computable.snd))
            Computable.fst))
        (com_126 hV
          (computable_polynomial_part_pow (computable_nat_add_3 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computable_binary_differential_bound : Computable₂ rank_growth_bound :=
  show Computable fun p : ℕ × ℕ => 3 * derivative_index p.1 p.2 from
    com_126 (Computable.const 3) computable_curve_difference_bound

theorem effective_curve_condition : differential_estimate_condition_2 :=
  ⟨computable_curve_difference, computable_curve_difference_bound, computable_binary_differential_bound⟩

end Corollaries_1
