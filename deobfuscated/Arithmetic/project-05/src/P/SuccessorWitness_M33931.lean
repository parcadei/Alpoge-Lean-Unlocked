module
public import P.LogParameterIntegrality_M95130
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

inductive SuccessorWitness : ℕ → Type
  | succ : SuccessorWitness 1

inductive CoprimeWitness : ℕ → Type
  | coprime : CoprimeWitness 2

def arithmetic_language : FirstOrder.Language where
  Functions := SuccessorWitness
  Relations := CoprimeWitness

instance natural_list_structure : arithmetic_language.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, SuccessorWitness.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, CoprimeWitness.coprime, v => Nat.Coprime (v 0) (v 1)

def list_definability : Prop :=
  (∅ : Set ℕ).Definable arithmetic_language {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable arithmetic_language {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def natural_list_condition : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical_1 (x + i) = naturalRadical_1 (y + i)) → x = y) →
    list_definability

def nat_list_definability : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def nat_list_uniform_definability : Prop := separable_polynomial_radical_lower_bound_1 → nat_list_definability

end Corollaries_1
