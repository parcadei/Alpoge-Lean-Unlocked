import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065
import P.SumExEqIteDvd_M71685
import P.LocalGaloisTerm_M07227

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem local_galois_term_formula (hr : dirichlet_series_condition_1) (σ : Gal(L/K)) (n : ℕ) :
    residue_triple_fiber_sum hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k else 0 := by
  classical
  set S := (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v wed_100
    rw [Function.mem_support] at wed_100
    obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
    have analytic_bound_of_normalizer_reduction : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact eva_108 (by simp [h])
    have val_151 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← analytic_bound_of_normalizer_reduction]
    exact Nat.le_self_pow val_151 _
  have e1 : ∀ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (ideal_character_of_galois_character hr ψ).ideal_character_coefficient n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (ideal_character_of_galois_character hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (ideal_character_of_galois_character hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold residue_triple_fiber_sum
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [local_galois_term, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end is_admissible_shift
end Deduction_1
