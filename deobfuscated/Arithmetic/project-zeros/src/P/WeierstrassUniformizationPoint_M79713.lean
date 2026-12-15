module
public import Mathlib
public import P.CardCarryPairsLe_M43925

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace com_125.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def weierstrass_uniformization_point (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end com_125.Field
