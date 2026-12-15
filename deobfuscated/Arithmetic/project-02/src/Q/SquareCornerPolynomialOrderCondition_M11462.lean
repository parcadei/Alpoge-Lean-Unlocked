module
public import Q.ExistsNonzeroMinorAndLargerVanish_M84779

@[expose] public section

namespace ring_filtration_prime_polynomial_condition
open Finset FiniteModularCombinatorics FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section
variable [Val]

def square_corner_polynomial_order_condition : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → modular_matrix_space k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → modular_matrix_space k), ∃ (pos : ℕ → J → modular_matrix_space k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end ring_filtration_prime_polynomial_condition
