import P.ExistsBoundedCounterexampleCondition_M79665

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality

open NumberField Matrix Complex

def computable_monotone_above_id (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality

end

namespace ExplicitBounds_1.ArithmeticBounds.IntegerDegree

open NumberField Polynomial Module IntermediateField

theorem computable_nat_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := IntegerIndex.primrec_nat_pow.to_comp.comp hf hg

theorem computable_nat_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_nat_mul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end ExplicitBounds_1.ArithmeticBounds.IntegerDegree

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality

open NumberField Matrix Complex

def nat_function_growth_condition_5 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem computable_monotone_above_id.computable_bound_imp_growth (h : computable_monotone_above_id f) : nat_function_growth_condition_5 f := ⟨h.1, h.2.1⟩

theorem computable_const_nat_1 (k : ℕ) : nat_function_growth_condition_5 fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem computable_identity : nat_function_growth_condition_5 fun n => n := ⟨.id, monotone_id⟩

theorem nat_function_growth_condition_5.add (h : nat_function_growth_condition_5 f) (k : nat_function_growth_condition_5 g) :
    nat_function_growth_condition_5 fun n => f n + g n :=
    ⟨IntegerDegree.computable_nat_add h.1 k.1, h.2.add k.2⟩

theorem nat_function_growth_condition_5.mul (h : nat_function_growth_condition_5 f) (k : nat_function_growth_condition_5 g) :
    nat_function_growth_condition_5 fun n => f n * g n :=
  ⟨IntegerDegree.computable_nat_mul h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem nat_function_growth_condition_5.pow (h : nat_function_growth_condition_5 f) (k : nat_function_growth_condition_5 g) :
    nat_function_growth_condition_5 fun n => (f n + 1) ^ g n :=
  ⟨IntegerDegree.computable_nat_pow (IntegerDegree.computable_nat_add h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality

end

namespace ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality

open NumberField Matrix Complex

theorem exists_computable_majorant_1 {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, computable_monotone_above_id Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end ExplicitBounds_1.ArithmeticBounds.derivation_scalar_integrality
