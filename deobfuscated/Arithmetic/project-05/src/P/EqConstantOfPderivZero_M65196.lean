module
public import Mathlib

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1

theorem eq_constant_of_pderiv_zero {σ E : Type} [Field E] [CharZero E] (f : MvPowerSeries σ E)
    (hf : ∀ j, MvPowerSeries.pderiv j f = 0) :
    f = algebraMap E (MvPowerSeries σ E) (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.c_eq_algebraMap]
  refine MvPowerSeries.pderiv.ext (fun i => ?_) ?_
  · rw [hf i, MvPowerSeries.pderiv_C]
  · rw [MvPowerSeries.constantCoeff_C]

end Corollaries_1.GeneratedCotangent_1
