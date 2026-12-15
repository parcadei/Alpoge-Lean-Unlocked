module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def lifted_character (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  induced_function_condition (distinguished_galois_subgroup K M) (subgroup_character_sum fun g : Gal(M/K) => cyclotomic_galois_character ρ (AlgEquiv.restrictNormalHom L g))

end

end ExtendedRiemannHypothesis_1
