import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

noncomputable def ideal_character_coefficient (c : IdealCharacterData K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def tendsto_of_flat_valuation_transfer : IdealCharacterData K where
  toFun _ := 1
  modulus := ⊤
  real_places := ∅
  modulus_ne_bot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end IdealCharacterData

namespace DedekindSeries

noncomputable def number_field_von_mangoldt (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def column_minor_polynomial (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K]

theorem differentiable_column_minor_polynomial : Differentiable ℂ (column_minor_polynomial hFE K) :=
  (hFE K).choose_spec.1

theorem column_minor_polynomial_one_sub (s : ℂ) : column_minor_polynomial hFE K (1 - s) = column_minor_polynomial hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem completed_zeta_formula {s : ℂ} (hs : 1 < s.re) : column_minor_polynomial hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end DedekindSeries

end Deduction_1
