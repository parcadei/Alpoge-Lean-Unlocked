module
public import P.DerivationMvPolynomialAevalEqSum_M75620

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

instance mv_power_series_domain {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev field_tuple (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev field_of_selected_series {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (definable_exists_of_reindexing : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (field_tuple F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d) (Φ (w (definable_exists_of_reindexing l))))

end Corollaries_1.GeneratedCotangent_1
