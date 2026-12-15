module
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueDistributions_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def update_equivariant_domain_map {G : Type} {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N N₁ : ℕ) (γ : G → EquivariantDomainMap 𝓔 N)
    (D : residue_family G κ m → ZMod N₁) : G → EquivariantDomainMap 𝓔 N :=
  fun g => twist_equivariant_map (γ g) fun β : NormalizedWeightCoordinates κ m => D ((g, β.1), β.2)

end ResidueDistributions_1

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
