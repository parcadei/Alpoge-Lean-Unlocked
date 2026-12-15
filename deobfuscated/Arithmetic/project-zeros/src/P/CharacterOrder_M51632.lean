module

public import P.GaloisSeries_M82919
public import P.InducedFunctionCondition_M41277
public import P.IdealCharacterData_M79029
public import P.DirichletSeriesCondition_M84816
public import P.ExistsAevalCompatibleSpecialization_M98670
public import P.DedekindZetaCondition_M87040

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def character_order {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def finite_character_condition {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, complex_character_condition θ → 0 ≤ (∑ g, θ g * χ g).re

end

end ExtendedRiemannHypothesis_1
