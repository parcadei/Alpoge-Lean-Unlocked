import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def character_extension_condition {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.ideal_character_condition then s - 1 else 1) * c.ideal_character_series_1 s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end Deduction_1.IdealSeries
