import P.IntegralPolynomialNormCondition_M86531
import P.PairedGeneratorFrames_M93603

noncomputable section

namespace ExplicitBounds_1.IntegralCoordinates_2

abbrev FramedExponentData (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def FramedExponentData.place_degree_bound (f : FramedExponentData B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def FramedExponentData.shift (f : FramedExponentData B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def FramedExponentData.framed_exponent_bound (l c W : ℕ) (f : FramedExponentData B s A) : ℕ :=
  if f.2.1 = 0 then (if f.place_degree_bound = 0 then 0 else min (l + c + ∑ i, (f.place_degree_bound i).natAbs) W)
  else W

abbrev framed_exponent_index (γ Φ B : Type) (s A : ℕ) :=
  IntegralPolynomialModel.PolynomialFamilyData γ (Fin s ⊕ FramedExponentData B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (FramedExponentData B s A)

end ExplicitBounds_1.IntegralCoordinates_2

end
