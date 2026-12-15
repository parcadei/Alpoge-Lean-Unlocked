module
public import P.DedekindConditionOfLocalHypotheses_M15260

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain Polynomial

private lemma eval_bivariate_mul_right {R : Type} [CommRing R] {n : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ n) (e z : R) : eval_bivariate n f (e * z) z = z ^ n * f.eval e := by
  rw [eval_bivariate, eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hme_111 : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hme_111, mul_pow]
  ring

private lemma eval_bivariate_sub_factorization {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x y z : R) :
    eval_bivariate n f x z - eval_bivariate n f y z = (x - y) * ∑ i ∈ Finset.range (n + 1),
      f.coeff i * (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) * z ^ (n - i) := by
  rw [eval_bivariate, eval_bivariate, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(f.coeff i * z ^ (n - i))) * geom_sum₂_mul x y i

private lemma eval_bivariate_factor_right_of_degree_lt {R : Type} [CommRing R] {n : ℕ} {f : R[X]}
    (hf : f.natDegree < n) (x z : R) :
    eval_bivariate n f x z = z * ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i - 1) := by
  rw [eval_bivariate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with h | rfl
  · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    have h1 : n - i - 1 = k := by omega
    rw [h1, hk, pow_succ]
    ring
  · simp [coeff_eq_zero_of_natDegree_lt hf]

private lemma eq_one_of_mul_eq_one_of_le_one_1 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : a * b = 1) : a = 1 :=
  le_antisymm ha <| calc
    1 = a * b := hab.symm
    _ ≤ a := mul_le_of_le_one_right' hb

theorem eval_bivariate_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X])
    (x z : R) : eval_bivariate n (f.map φ) (φ x) (φ z) = φ (eval_bivariate n f x z) := by
  simp [eval_bivariate, map_sum, coeff_map]

theorem eval_bivariate_eq_mul_eval_div {K : Type} [Field K] {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n)
    (x : K) {z : K} (hz : z ≠ 0) : eval_bivariate n f x z = z ^ n * f.eval (x / z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum, eval_bivariate]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hme_111 : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hzi : z ^ i ≠ 0 := pow_ne_zero _ hz
  rw [hme_111, div_pow]
  field_simp

theorem valuation_eval_of_integral_root {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {n : ℕ} {f : L[X]} (hf : f.natDegree ≤ n)
    (h_loc_16179 : ∀ i, v.valuation L (f.coeff i) ≤ 1) {e : L} (he : f.IsRoot e)
    (exi_115 : v.valuation L e ≤ 1) {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1)
    (hF : v.valuation L (eval_bivariate n f x z) = 1) : v.valuation L (x - e * z) = 1 := by
  set w := v.valuation L
  have h_lt_176 : w (e * z) ≤ 1 := by rw [map_mul]; exact mul_le_one' exi_115 hz
  have hQ : w (∑ i ∈ Finset.range (n + 1),
      f.coeff i * (∑ j ∈ Finset.range i, x ^ j * (e * z) ^ (i - 1 - j)) * z ^ (n - i)) ≤ 1 := by
    refine w.map_sum_le fun i _ => ?_
    rw [map_mul, map_mul, map_pow]
    refine mul_le_one' (mul_le_one' (h_loc_16179 i) (w.map_sum_le fun j _ => ?_)) (pow_le_one' hz _)
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hx _) (pow_le_one' h_lt_176 _)
  have hfac := eval_bivariate_sub_factorization n f x (e * z) z
  rw [eval_bivariate_mul_right hf, he.eq_zero, mul_zero, sub_zero] at hfac
  rw [hfac, map_mul] at hF
  exact eq_one_of_mul_eq_one_of_le_one_1 ((w.map_sub _ _).trans (max_le hx h_lt_176)) hQ hF

theorem valuation_eval_integral_coefficients {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {n : ℕ} {f : L[X]} (hf : f.natDegree < n)
    (h_loc_16179 : ∀ i, v.valuation L (f.coeff i) ≤ 1) {x z : L} (hx : v.valuation L x ≤ 1)
    (hz : v.valuation L z ≤ 1) (hF : v.valuation L (eval_bivariate n f x z) = 1) :
    v.valuation L z = 1 := by
  set w := v.valuation L
  have hQ : w (∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i - 1)) ≤ 1 := by
    refine w.map_sum_le fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (h_loc_16179 i) (pow_le_one' hx _)) (pow_le_one' hz _)
  rw [eval_bivariate_factor_right_of_degree_lt hf, map_mul] at hF
  exact eq_one_of_mul_eq_one_of_le_one_1 hz hQ hF

theorem valuation_le_one_of_is_integral_of_bounded {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {c : L} (hc : IsIntegral ℤ c) : v.valuation L c ≤ 1 :=
  v.valuation_le_one (⟨c, hc⟩ : 𝓞 L)

end Corollaries_1
