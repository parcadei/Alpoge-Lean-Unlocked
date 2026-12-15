import P.ErdosSzemeredi_M11896

namespace w_arith.E.MultiplicativeMajorantFamily

def primitive_recursion_condition_2 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def primitive_recursion_condition_1 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end w_arith.E.MultiplicativeMajorantFamily
