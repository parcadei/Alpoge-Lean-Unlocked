module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace w_arith.AnalyticHypotheses



def polynomial_quotient (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (polynomial_quotient A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (polynomial_quotient A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (polynomial_quotient A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev polynomial_quotient.polynomial_quotient_algebra : Algebra k (polynomial_quotient A) :=
  ((algebraMap A (polynomial_quotient A)).comp (algebraMap k A)).toAlgebra

end w_arith.AnalyticHypotheses
