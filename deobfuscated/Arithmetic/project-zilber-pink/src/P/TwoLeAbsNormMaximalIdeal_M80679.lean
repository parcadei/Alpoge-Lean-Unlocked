import Mathlib
import P.NumberFieldNormBound_M08264
import P.HasSumPrimePowerLog_M55028

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finite_places_ne_one_on_one_add_sum_or_coords (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v wed_100 => Ideal.dvd_span_singleton.mpr wed_100

private lemma two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma lift_differential_sum_eq (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN
  unfold number_field_norm_bound
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    have h_le_8635 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp wed_100
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have val_151 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨h_le_8635, h⟩, ite_eq_left h]
      subst h
      have h2 := two_le_abs_norm_maximal_ideal v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have exh_100 : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have h_le_8701 : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr exh_100
      have matrix_comparison_of_local_data : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v wed_100
    rw [Set.Finite.coe_toFinset]
    by_contra h_loc_21411
    exact wed_100 (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => h_loc_21411 h'.1)

private lemma logarithmic_coefficient_prime_sum (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact lift_differential_sum_eq N hN n

theorem summable_prime_correction_div_log {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [logarithmic_coefficient_prime_sum N hN]
  exact LSeriesSummable.sum fun v _ => (has_sum_prime_power_log (two_le_abs_norm_maximal_ideal v) hs).summable

open scoped Classical in
theorem lseries_eq_finsum_neg_log {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN
  rw [logarithmic_coefficient_prime_sum N hN,
    LSeries_sum fun v _ => (has_sum_prime_power_log (two_le_abs_norm_maximal_ideal v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v wed_100 => ?_
    have h_le_8635 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp wed_100
    rw [ite_eq_left h_le_8635]
    exact (has_sum_prime_power_log (two_le_abs_norm_maximal_ideal v) hs).tsum_eq
  · intro v wed_100
    rw [Set.Finite.coe_toFinset]
    by_contra h_loc_21411
    exact wed_100 (ite_eq_right h_loc_21411)

end SchemeSetting_1

end Deduction_1
