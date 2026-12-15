module

public import P.SquareCornerBounds_M08298
public import P.LatticePointCastNeZero_M28627

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledIndexMaps

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem indexed_siegel_family_estimate {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt exists_specialization_aeval_ne_zero : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (h_loc_14615 : lattice_point_condition ν exists_specialization_aeval_ne_zero) (t : ℝ≥0) (R : ℕ) (z : Fin k → Inv_100 w Γ)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((has_100 hν pt t R z).Y X) = isi_100 ((has_100 hν exists_specialization_aeval_ne_zero t R z).Y X) := by
  change isi_100 (siegel_family_value hν pt t R z X) = isi_100 (siegel_family_value hν exists_specialization_aeval_ne_zero t R z X)
  simp only [siegel_family_value]
  rw [gauss_valuation_smul, gauss_valuation_smul, invariant_tuple_estimate hν exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_14615 t R z X]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledIndexMaps
