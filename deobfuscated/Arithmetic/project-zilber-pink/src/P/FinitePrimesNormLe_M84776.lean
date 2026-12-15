import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.FrobeniusCardMulOrder_M42177

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def frobenius_prime_set (σ : Gal(L/K)) (x : ℝ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {Q | Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal ∧
    (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ x}

private lemma finite_primes_norm_le (x : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  have hT : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
      (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)
  refine hT.subset ?_
  intro v wed_100
  exact Nat.le_floor wed_100

omit [IsGalois K L] in
private lemma finite_primes_over (v : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal}.Finite := by
  have := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro Q hQ
  exact ⟨Q.isPrime, ⟨hQ.symm⟩⟩

theorem finite_bounded_primes_of_aut (σ : Gal(L/K)) (x : ℝ) : (frobenius_prime_set σ x).Finite := by
  refine ((finite_primes_norm_le (K := K) x).biUnion fun v _ => finite_primes_over (L := L) v).subset ?_
  intro Q hQ
  simp only [Set.mem_iUnion]
  exact ⟨HeightOneSpectrum.under (𝓞 K) Q, hQ.2.2, rfl⟩

theorem frobenius_count_mul_centralizer (σ : Gal(L/K)) (x : ℝ) :
    (frobenius_prime_set σ x).ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) * count_prime_ideals (frobenius_prime_set_1 σ) x := by
  classical
  have hS := finite_bounded_primes_of_aut σ x
  have hT : {v ∈ frobenius_prime_set_1 σ | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite :=
    (finite_primes_norm_le (K := K) x).subset fun v wed_100 => wed_100.2
  have key : hS.toFinset.card = ∑ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro Q hQ
    rw [Set.Finite.coe_toFinset] at hQ
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, hQ.2.2⟩
  have hlo_133 : ∀ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card * orderOf σ =
        Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    intro v wed_100
    rw [Set.Finite.mem_toFinset] at wed_100
    rw [← frobenius_card_mul_order σ v wed_100.1, ← Set.ncard_coe_finset]
    congr 2
    ext Q
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hQ, rfl⟩
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨rfl, hQ.1, hQ.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      have hv' : HeightOneSpectrum.under (𝓞 K) Q = v := HeightOneSpectrum.ext_iff.mpr h0
      subst hv'
      exact ⟨(Set.Finite.mem_toFinset hS).mpr ⟨h1, h2, wed_100.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hS, key, Finset.sum_mul, Finset.sum_congr rfl hlo_133,
    Finset.sum_const, smul_eq_mul, count_prime_ideals, Set.ncard_eq_toFinset_card _ hT, mul_comm]

end

end is_admissible_shift
end Deduction_1
