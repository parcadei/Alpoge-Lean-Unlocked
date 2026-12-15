module
public import Q.GradedFractionGenerators_M50374

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
open Classical
noncomputable section

def ordered_pivot_value {α : Type} [LinearOrder α] {u : ℕ} (l : modular_matrix_space u × Fin u) (it : modular_matrix_space u → α) (p : modular_matrix_space u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def PermutedRelationCompatibility {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (modular_matrix_space u × Fin u) → (modular_matrix_space u → α) → Prop
  | [], _ => True
  | l :: separating_coordinates_smul, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      PermutedRelationCompatibility key separating_coordinates_smul (ordered_pivot_value l it)
def exists_short_permuted_relation_test : Prop := ∀ u, ∃ ly : List (modular_matrix_space u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : modular_matrix_space u → α, PermutedRelationCompatibility key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end FiniteCombinatorics_1
