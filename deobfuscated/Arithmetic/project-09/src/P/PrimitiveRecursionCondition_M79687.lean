import P.Tower_M02726

namespace w_arith.E.MultiplicativeMajorantFamily

def primitive_recursion_condition_2 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def primitive_recursion_condition_1 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def primitive_recursive_condition_4 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def effective_computation_condition : Prop := Computable₂ tower_1

def primitive_recursive_condition_2 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ tower_1 m n ∧ (m ≤ m' → n ≤ n' → tower_1 m n ≤ tower_1 m' n') ∧
    tower_1 m (tower_1 m' n) = tower_1 (m + m') n ∧
    ∀ a b : ℕ, a ≤ tower_1 m n → b ≤ tower_1 m n →
      a + b ≤ tower_1 (m + 3) n ∧ a * b ≤ tower_1 (m + 3) n ∧ a ^ b ≤ tower_1 (m + 3) n

end w_arith.E.MultiplicativeMajorantFamily
