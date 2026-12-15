import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses

open NumberField IsDedekindDomain int_106 Height

def nsmul_surjective_and_card_ker_1 : Prop :=
  ∀ (K : Equ_100) (A : Abe_100 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := TranslatedThresholdFamily A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := TranslatedThresholdFamily A) n).ker = n ^ (2 * dim A)

end PairedCoreHypotheses
