module
public import P.KroneckerReductionHypotheses_M40439
public import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma exists_prime_log_le_log_norm {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 :=
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod, ← Multiset.prod_coe,
    v.isPrime.multiset_prod_mem_iff_exists_mem] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
  refine ⟨q, Nat.prime_of_mem_primeFactorsList hq, hav, ?_⟩
  exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactorsList hq))

theorem exists_prime_support_log_bound {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), finite_place_order v x ≠ 0 → ∃ l ∈ S, (l : 𝓞 K) ∈ v.asIdeal) ∧
      ∑ l ∈ S, Real.log l ≤ 2 * finrank ℚ K * ht x := by
  classical
  choose p hp h_loc_17970 exh_100 using exists_prime_log_le_log_norm (K := K)
  refine ⟨(prime_support x).image p, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact hp v
  · intro v wed_100
    refine ⟨p v, Finset.mem_image_of_mem _ ((mem_valuation_support_iff hx).mpr fun h1 ↦ wed_100 ?_), h_loc_17970 v⟩
    simp [finite_place_order, h1]
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    calc ∑ l ∈ (prime_support x).image p, Real.log l
        ≤ ∑ v ∈ prime_support x, Real.log (p v) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
      _ ≤ ∑ v ∈ prime_support x, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ exh_100 v
      _ = finrank ℚ K * finite_prime_weight (prime_support x) := by
          rw [finite_prime_weight, mul_div_cancel₀ _ hd.ne']
      _ ≤ finrank ℚ K * (2 * ht x) :=
          mul_le_mul_of_nonneg_left (ideal_height_le_twice_height x) hd.le
      _ = 2 * finrank ℚ K * ht x := by ring

end Corollaries_1
