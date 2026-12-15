import Mathlib
import P.NumberFieldNormBound_M08264
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

theorem prime_mem_of_abs_norm_pow_eq (v : HeightOneSpectrum (𝓞 K)) {p j k : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (h : Ideal.absNorm v.asIdeal ^ j = p ^ k) : (p : 𝓞 K) ∈ v.asIdeal := by
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ^ j ∈ v.asIdeal :=
    Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) j (by omega)
  have hpk : (p : 𝓞 K) ^ k ∈ v.asIdeal := by
    have h' : ((Ideal.absNorm v.asIdeal ^ j : ℕ) : 𝓞 K) = ((p ^ k : ℕ) : 𝓞 K) := by rw [h]
    push_cast at h'
    rwa [← h']
  exact v.isPrime.mem_of_pow_mem k hpk

theorem coprime_nat_not_mem_prime_ideal (v : HeightOneSpectrum (𝓞 K)) {p N : ℕ}
    (hp : (p : 𝓞 K) ∈ v.asIdeal) (h_loc_6042 : p.Coprime N) : (N : 𝓞 K) ∉ v.asIdeal := by
  intro hN
  have hc : IsCoprime (p : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr h_loc_6042
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : 𝓞 K) * (p : 𝓞 K) + (b : 𝓞 K) * (N : 𝓞 K) = 1 := by
    have h2 := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at h2
    exact h2
  have bounded_field_representation_one : (1 : 𝓞 K) ∈ v.asIdeal := by
    rw [← h1]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp) (v.asIdeal.mul_mem_left _ hN)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr bounded_field_representation_one)

theorem is_prime_pow_abs_norm_pow (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    IsPrimePow (Ideal.absNorm v.asIdeal ^ j) := by
  obtain ⟨q, f, hq, hf, he⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
  rw [he, ← pow_mul]
  exact ⟨q, f * j, hq.prime, Nat.mul_pos hf (by omega), rfl⟩

end SchemeSetting_1

end Deduction_1
