import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.SumExEqIteDvd_M71685
import P.LocalGaloisTerm_M07227
import P.SpecializationComparison_M67782
import P.PrimeLogNormSumBound_M21611
import P.LocalGaloisTermFormula_M36718
import P.PrimePowerLogSumLe_M86167
import P.GaloisWeightEqFiniteSum_M95318
import P.NumberFieldConstantNonneg_M53053

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem log_prime_norm_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem power_indicator_sum_zero {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have val_151 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow val_151 a
  omega

private theorem finsum_over_bounded_primes {X : Type} [AddCommMonoid X] (n M : ℕ) (h_le_6398 : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v wed_100
  rw [Function.mem_support] at wed_100
  by_contra hvs
  apply wed_100
  apply power_indicator_sum_zero
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem galois_weight_eq_finite_sum (σ : Gal(L/K)) (n M : ℕ) (h_le_6398 : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    galois_weight σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobenius_prime_set_1 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold galois_weight
  simp only [ite_and]
  exact finsum_over_bounded_primes n M h_le_6398 _ s hs

open scoped Classical in
private theorem substituted_monomial_bounds (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobenius_prime_set_1 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobenius_prime_set_1 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ distinguished_finite_places K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := log_prime_norm_nonneg v
  by_cases wed_100 : v ∈ distinguished_finite_places K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobenius_prime_set_1 τ :=
      fun ⟨τ, _, hτ⟩ => exceptional_prime_not_frobenius wed_100 τ hτ
    obtain ⟨h1, h2, h3⟩ := local_galois_term_nonneg hr hab σ v hk wed_100
    rw [if_pos wed_100, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [local_galois_term_eq_indicator hr hab σ v hk wed_100, if_neg wed_100]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem galois_coefficient_im_eq_zero (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (residue_triple_fiber_sum hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n).toFinset :=
    fun v wed_100 => (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n).mem_toFinset.mpr wed_100
  rw [local_galois_term_formula, finsum_over_bounded_primes n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (substituted_monomial_bounds hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem galois_weight_le_coefficient (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * galois_weight σ n ≤ (residue_triple_fiber_sum hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n).toFinset :=
    fun v wed_100 => (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n).mem_toFinset.mpr wed_100
  rw [local_galois_term_formula, finsum_over_bounded_primes n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k) _ hs,
    galois_weight_eq_finite_sum σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (substituted_monomial_bounds hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem galois_weight_sum_error_bound (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * galois_weight σ n) ≤
      2 * number_field_constant L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with h_loc_22791
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with h_arg_11927
  set R' := (finite_height_one_ideals (K := K) (L := L)).toFinset with hR'
  set U := (DedekindSeries.finite_height_one_of_abs_norm_le (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v wed_100 => Finset.mem_union_left _ ((DedekindSeries.finite_height_one_of_abs_norm_le (K := K) N).mem_toFinset.mpr wed_100)
  have exists_square_parameter_configuration : ∀ n ∈ Finset.Iic N, (residue_triple_fiber_sum hr σ n).re - g * galois_weight σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ distinguished_finite_places K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [local_galois_term_formula, finsum_over_bounded_primes n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * local_galois_term hr σ v k) _ hsU,
      galois_weight_eq_finite_sum σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (substituted_monomial_bounds hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have h_mem_1268 : U.filter (· ∈ distinguished_finite_places K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [h_arg_11927]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have h_le_3333 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_le_1119 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have h_ne_zero_180 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h_le_612 : Real.log N ≤ Real.log x := Real.log_le_log h_le_1119 h_le_3333
  have hD : 0 ≤ number_field_constant L := number_field_constant_nonneg L
  have exc_100 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * number_field_constant L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast two_le_abs_norm_maximal_ideal v
      _ = ∑ᶠ v ∈ distinguished_finite_places K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ finite_height_one_ideals).symm
      _ ≤ 2 / g * number_field_constant L := prime_log_norm_sum_bound
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * number_field_constant L := by
    have e : 2 / g * number_field_constant L * g = 2 * number_field_constant L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * number_field_constant L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * number_field_constant L := e
  calc ∑ n ∈ Finset.Iic N, ((residue_triple_fiber_sum hr σ n).re - g * galois_weight σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ distinguished_finite_places K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum exists_square_parameter_configuration
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ distinguished_finite_places K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ distinguished_finite_places K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with wed_100
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, h_mem_1268]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prime_power_log_sum_le _ N (two_le_abs_norm_maximal_ideal v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left exc_100 (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * number_field_constant L) * Real.log N := mul_le_mul_of_nonneg_right h3 h_ne_zero_180
    _ ≤ 2 * number_field_constant L * Real.log x := mul_le_mul_of_nonneg_left h_le_612 (by positivity)

end

end is_admissible_shift
end Deduction_1
