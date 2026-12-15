import Mathlib
import P.NumberFieldNormBound_M08264
import P.TwoLeAbsNormMaximalIdeal_M80679

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finite_places_ne_one_on_one_add_sum_or_coords (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v wed_100
  exact Ideal.dvd_span_singleton.mpr wed_100

private lemma one_lt_abs_norm_height_one (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma norm_abs_norm_cpow_neg_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := one_lt_abs_norm_height_one v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma one_sub_abs_norm_cpow_ne_zero (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := norm_abs_norm_cpow_neg_lt_one v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma height_one_euler_product (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    dedekind_zeta_factor N K s = ∏ v ∈ (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold dedekind_zeta_factor
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v wed_100
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using wed_100
    simp only [hv', ↓reduceIte]
  · intro v wed_100
    simp only [Function.mem_mulSupport] at wed_100
    have wed_100 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at wed_100
    rw [Set.Finite.coe_toFinset]
    exact wed_100

open scoped Classical in
private lemma finsum_log_eq_sum_prime_divisors (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v wed_100
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using wed_100
    simp only [hv', ↓reduceIte]
  · intro v wed_100
    simp only [Function.mem_support] at wed_100
    have wed_100 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at wed_100
    rw [Set.Finite.coe_toFinset]
    exact wed_100

theorem euler_product_eq_exp_neg_lseries {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    dedekind_zeta_factor N K s =
      exp (-LSeries (fun n ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [lseries_eq_finsum_neg_log hN hs, finsum_log_eq_sum_prime_divisors N hN s, height_one_euler_product N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (one_sub_abs_norm_cpow_ne_zero v hs)]

theorem differentiable_finite_euler_product {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (dedekind_zeta_factor N K) := by
  have h : dedekind_zeta_factor N K = ∏ v ∈ (finite_places_ne_one_on_one_add_sum_or_coords (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, height_one_euler_product N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have eva_108 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := one_lt_abs_norm_height_one v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl eva_108))

theorem finite_euler_product_ne_zero {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : dedekind_zeta_factor N K s ≠ 0 := by
  rw [euler_product_eq_exp_neg_lseries hN hs]
  exact Complex.exp_ne_zero _

end SchemeSetting_1

end Deduction_1
