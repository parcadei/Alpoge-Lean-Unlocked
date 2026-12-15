import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def ideal_character_of_galois_character (hr : dirichlet_series_condition_1) (ψ : Gal(L/K) →* ℂˣ) : IdealCharacterData K :=
  (hr K L ψ).choose

variable (K L) in
def sum_ex_eq_ite_dvd_1 : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def residue_triple_fiber_sum (hr : dirichlet_series_condition_1) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (ideal_character_of_galois_character hr ψ).ideal_character_coefficient n

open scoped Classical in
def galois_weight (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobenius_prime_set_1 τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def galois_index_action (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ frobenius_prime_set_1 σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end is_admissible_shift
end Deduction_1
