module
public import P.SkolemBoundCondition_M00016

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def recurrenceStep_1 (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence_1 (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep_1 a)^[m] init).headD 0

def recurrence_size (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def IsSimpleList_1 (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly_1 fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly_1 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def computable_positivity_of_simple_recurrence : Prop :=
  rational_abc_inequality_6 → ∀ C : ℕ × ℕ → ℕ, Computable C → uniform_polynomial_bound_condition_3 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList_1 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m)

def skolem_positivity_condition_5 : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → PositivityFiniteWith_1 N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList_1 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m)

end w_arith.Roth_1.Subspace_1
