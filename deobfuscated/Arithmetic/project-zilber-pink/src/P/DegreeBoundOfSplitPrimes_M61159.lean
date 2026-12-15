import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma split_prime_card_eq_finrank (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ)
    (F : ℕ → ℝ) (hF0 : ∀ N : ℕ, n < N → F N = 0) (h_le_8312 : ∀ N : ℕ, 0 ≤ F N) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) := by
  classical
  have h_finite_71 := DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n
  have h_finite_21 := DedekindSeries.finite_height_one_of_abs_norm_le (K := M) n
  set h_loc_5598 := h_finite_71.toFinset with hSK
  set stabilizer_lift_compatibility := h_finite_21.toFinset with hSM
  set A := h_loc_5598.filter (· ∈ T) with hA
  set U : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 M)) :=
    fun v => stabilizer_lift_compatibility.filter (fun w => w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)) with hU
  have hL : ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) = ∑ v ∈ A, F (Ideal.absNorm v.asIdeal) := by
    apply finsum_mem_eq_sum_of_subset
    · rintro v ⟨h_loc_17048, wed_100⟩
      rw [Function.mem_support] at wed_100
      rw [Finset.mem_coe, hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset]
      refine ⟨?_, h_loc_17048⟩
      by_contra h
      have h' : n < Ideal.absNorm v.asIdeal := by simpa using h
      exact wed_100 (hF0 _ h')
    · intro v wed_100
      rw [Finset.mem_coe, hA, Finset.mem_filter] at wed_100
      exact wed_100.2
  have hR : ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ stabilizer_lift_compatibility, F (Ideal.absNorm w.asIdeal) := by
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, hSM, Set.Finite.mem_toFinset]
    by_contra h
    have h' : n < Ideal.absNorm w.asIdeal := by simpa using h
    exact hw (hF0 _ h')
  have hcard : ∀ v ∈ A, (U v).card = Module.finrank K M := by
    intro v wed_100
    rw [hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset] at wed_100
    have h_loc_21870 : Ideal.absNorm v.asIdeal ≤ n := by simpa using wed_100.1
    have h_loc_4613 : ((U v : Finset _) : Set (HeightOneSpectrum (𝓞 M))) =
        {w | w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} := by
      ext w
      rw [Finset.mem_coe, hU, Finset.mem_filter, hSM, Set.Finite.mem_toFinset]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have : Ideal.absNorm w.asIdeal ≤ n := by rw [(hT v wed_100.2).2 _ h]; exact h_loc_21870
        simpa using this
    have h_loc_2541 : HeightOneSpectrum.asIdeal '' {w : HeightOneSpectrum (𝓞 M) |
        w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} = v.asIdeal.primesOver (𝓞 M) := by
      ext P
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hP
        exact ⟨⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩, hP, rfl⟩
    rw [← Set.ncard_coe_finset, h_loc_4613, ← Set.ncard_image_of_injective _
      (fun a b h => HeightOneSpectrum.ext h), h_loc_2541, (hT v wed_100.2).1]
  have hsum : ∀ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) =
      (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal) := by
    intro v wed_100
    have h_loc_17048 : v ∈ T := (Finset.mem_filter.mp wed_100).2
    rw [Finset.sum_congr rfl (g := fun _ => F (Ideal.absNorm v.asIdeal)), Finset.sum_const,
      hcard v wed_100, nsmul_eq_mul]
    intro w hw
    rw [(hT v h_loc_17048).2 _ (Finset.mem_filter.mp hw).2]
  have hdisj : (A : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint U := by
    intro v _ v' _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    apply eva_108
    have h1 := ((Finset.mem_filter.mp hw).2.2).over
    have h2 := ((Finset.mem_filter.mp hw').2.2).over
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hsub : A.biUnion U ⊆ stabilizer_lift_compatibility := by
    intro w hw
    obtain ⟨v, -, hw⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hw).1
  rw [hL, hR, Finset.mul_sum]
  calc ∑ v ∈ A, (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal)
      = ∑ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_congr rfl (fun v wed_100 => (hsum v wed_100).symm)
    _ = ∑ w ∈ A.biUnion U, F (Ideal.absNorm w.asIdeal) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ w ∈ stabilizer_lift_compatibility, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => h_le_8312 _)

open scoped Classical in
theorem degree_bound_of_split_primes (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      DedekindSeries.number_field_von_mangoldt M n := by
  have h0 : ∀ N : ℕ, n < N →
      (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) = 0 := by
    intro N hN
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with heq
    swap
    · rfl
    exfalso
    have val_151 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have := Nat.le_self_pow val_151 N
    omega
  have hnn : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) := by
    intro N
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.log_natCast_nonneg N
    · exact le_refl 0
  exact split_prime_card_eq_finrank K M T hT n
    (fun N => ∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) h0 hnn

end

end is_admissible_shift
end Deduction_1
