import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def plucker_coordinates (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def finite_place_pair_weight (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def exi_103 (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (plucker_coordinates u u') / (finite_place_pair_weight w u * finite_place_pair_weight w u')

noncomputable def exists_approximation_of_norm_lt (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (exi_103 w u u' ^ D / w (p : L)))

end NumberFieldPolynomials_1
