module
public import Q.CastTwoPowEqRpow_M38184
public import Q.BasedComparisonFamily_M15940
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : HomogeneousDerivationPolynomial K V → ℝ} {u v w : V}

lemma indicator_eq_zero_of_not {p : Prop} (h : ¬ p) : (algebraic_independent_of_adjoin_eq_top p : K) = 0 := by
  simp [algebraic_independent_of_adjoin_eq_top, h]

variable [DecidableEq ι]

end FiniteModularCombinatorics
