import Mathlib
import P.CubicSplittingHeightData_M33870
import P.TendstoOfFlatValuationTransfer_M58045

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def number_field_norm_bound (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def dedekind_zeta_factor (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def zeta_functional_factor (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  DedekindSeries.column_minor_polynomial hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def zeta_function_of_equation (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (zeta_functional_factor hFE K) 0

end SchemeSetting_1

end Deduction_1
