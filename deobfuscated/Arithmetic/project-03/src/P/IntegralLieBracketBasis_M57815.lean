import P.Core_M97261
import P.ParameterIdentities_M80337
import P.ExistsLocalIntegralOfValuationMem_M03451
import Mathlib

open Module
namespace finite_place_sum.ControlledLocalParameters

structure IntegralLieBracketBasis {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end finite_place_sum.ControlledLocalParameters
