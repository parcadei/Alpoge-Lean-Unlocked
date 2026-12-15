import Mathlib
import P.CubicSplittingHeightData_M33870
import P.CardGaloisIndexType_M27301

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def distinguished_prime_ideals : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ideal_congruent K M m v.asIdeal ⊤}

def distinguished_finite_places_1 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = v.asIdeal}

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
