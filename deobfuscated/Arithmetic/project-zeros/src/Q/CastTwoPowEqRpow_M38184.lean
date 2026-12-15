module
public import Q.ReindexBoundedFamily_M51274

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : HomogeneousDerivationPolynomial K V → ℝ} {u v w : V}

lemma cast_two_pow_eq_rpow (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by
  simp

end FiniteModularCombinatorics
