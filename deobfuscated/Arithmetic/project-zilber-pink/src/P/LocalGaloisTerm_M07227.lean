import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.SumExEqIteDvd_M71685

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def local_galois_term (hr : dirichlet_series_condition_1) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (ideal_character_of_galois_character hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def distinguished_finite_places : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end is_admissible_shift
end Deduction_1
