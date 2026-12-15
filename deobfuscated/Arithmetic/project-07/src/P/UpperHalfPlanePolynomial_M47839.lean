module

public import P.HeckeRepresentatives_M75613
public import P.UpperHalfPlaneValue_M15832
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace PolynomialMinor

def upper_half_plane_polynomial (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ hecke_representatives m, (X - C (upper_half_plane_value_2 (hecke_action x τ)))

end PolynomialMinor
