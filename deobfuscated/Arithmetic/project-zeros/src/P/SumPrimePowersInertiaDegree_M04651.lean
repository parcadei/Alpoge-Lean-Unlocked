import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma sum_pow_eq_reindex_multiples (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk eva_108
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at eva_108
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro shifted_commutator_sandwich_eq_zero _ _ mul_106 _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj eva_108
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at eva_108
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using eva_108
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma abs_norm_eq_under_pow (w : HeightOneSpectrum (𝓞 L)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 L) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), Ideal.absNorm_pow_inertiaDeg]

private lemma inertia_degree_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 L) :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(L/K))

private lemma one_lt_abs_norm_height_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

open scoped Classical in
theorem sum_prime_powers_inertia_degree (n : ℕ) :
    DedekindSeries.number_field_von_mangoldt L n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ j ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hL := DedekindSeries.finite_height_one_of_abs_norm_le (K := L) n
  have hK := DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n
  unfold DedekindSeries.number_field_von_mangoldt
  rw [finsum_eq_sum_of_support_subset _ (s := hL.toFinset) ?witt_pullback,
    finsum_eq_sum_of_support_subset _ (s := hK.toFinset) ?extend_matrix_subspace]
  case witt_pullback =>
    intro w hw
    rw [Function.mem_support] at hw
    obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 : Ideal.absNorm w.asIdeal ^ k = n := by
      by_contra h
      simp [h] at eva_108
    simp only [Finset.mem_Icc] at hk
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  case extend_matrix_subspace =>
    intro v wed_100
    rw [Function.mem_support] at wed_100
    obtain ⟨j, hj, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
    have h1 : Ideal.absNorm v.asIdeal ^ j = n := by
      by_contra h
      simp [h] at eva_108
    simp only [Finset.mem_Icc] at hj
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
  case maps =>
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
    rw [abs_norm_eq_under_pow (K := K) w] at hw
    exact le_trans (Nat.le_self_pow (inertia_degree_pos _).ne' _) hw
  refine Finset.sum_congr rfl fun v _ => ?_
  have hlo_133 : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
        Real.log (Ideal.absNorm w.asIdeal) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n
        then (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [abs_norm_eq_under_pow (K := K) w, hw.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hlo_133, Finset.sum_const, nsmul_eq_mul]
  rw [sum_pow_eq_reindex_multiples _ _ n (one_lt_abs_norm_height_one v) (inertia_degree_pos v)]
  have h_loc_5629 : ∀ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) *
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    intro k _
    split_ifs <;> push_cast <;> ring
  have hG : (∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h_loc_5629
  rw [hG]
  by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) = 0
  · rw [hc0, mul_zero, mul_zero]
  congr 1
  obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
  have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n := by
    by_contra h
    simp [h] at eva_108
  simp only [Finset.mem_Icc] at hk
  have hle : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v →
      Ideal.absNorm w.asIdeal ≤ n := by
    intro w hw
    rw [abs_norm_eq_under_pow (K := K) w, hw, ← h1]
    exact Nat.pow_le_pow_right (one_lt_abs_norm_height_one v).le (Nat.le_mul_of_pos_right _ (by omega))
  have h_loc_4613 : v.asIdeal.primesOver (𝓞 L) = (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ''
      ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
    ext Q
    constructor
    · rintro ⟨hQ, hlo⟩
      have eva_108 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
      let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, eva_108⟩
      have hw : w.under (𝓞 K) = v :=
        HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have exists_norm_reduction : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal exists_norm_reduction).symm⟩⟩
  rw [h_loc_4613, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
    Set.ncard_coe_finset]

end

end is_admissible_shift
end Deduction_1
