module
public import Mathlib

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

def integral_estimate_condition_1 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L)

def integral_bound_condition_1 : Prop :=
  ∀ (k S K L : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) →
      IsNoetherianRing (integralClosure S L) ∧ IsIntegrallyClosed (integralClosure S L) ∧
        IsFractionRing (integralClosure S L) L

def integer_integral_condition : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) ∧ IsNoetherianRing (integralClosure S L) ∧
      IsIntegrallyClosed (integralClosure S L) ∧ IsFractionRing (integralClosure S L) L

end w_arith.AbelianHeights_1.dedekind_fiber
