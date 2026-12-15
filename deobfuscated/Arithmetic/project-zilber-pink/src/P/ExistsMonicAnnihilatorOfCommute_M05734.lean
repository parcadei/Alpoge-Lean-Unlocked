module
public import P.TendstoOfFlatValuationTransfer_M81490

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def exists_monic_annihilator_of_commute (m : ℕ) : ℚ_[p] := (truncated_polynomial p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def padic_series_coeff : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), padic_series_coeff i * exists_monic_annihilator_of_commute p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem padic_series_coeff_zero : padic_series_coeff p 0 = 1 := by simp [padic_series_coeff]

theorem separable_annihilator_zero : exists_monic_annihilator_of_commute p 0 = 0 := by rw [exists_monic_annihilator_of_commute, truncated_polynomial_constant_coeff_zero hp.out.ne_zero]

theorem series_coeff_one : exists_monic_annihilator_of_commute p 1 = 1 := by
  rw [exists_monic_annihilator_of_commute, truncated_polynomial, Finset.sum_range_one]
  simp

theorem trunc_coeff_eq_series_coeff {m J : ℕ} (h : m < p ^ J) :
    (truncated_polynomial p (fun _ => (1 : ℚ_[p])) J).coeff m = exists_monic_annihilator_of_commute p m := by
  obtain ⟨q, hq⟩ := pow_dvd_trunc_sub (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [exists_monic_annihilator_of_commute, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem padic_series_coeff_recurrence (m : ℕ) : m * padic_series_coeff p m = ∑ i ∈ Finset.range (m + 1), padic_series_coeff p i * exists_monic_annihilator_of_commute p (m - i) := by
  rcases m with _ | n
  · simp [separable_annihilator_zero]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, separable_annihilator_zero, mul_zero, add_zero, Finset.sum_range, padic_series_coeff]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem padic_series_coeff_one : padic_series_coeff p 1 = 1 := by
  simpa [Finset.sum_range_succ, padic_series_coeff_zero, separable_annihilator_zero, series_coeff_one] using padic_series_coeff_recurrence (p := p) 1

theorem truncation_agrees_below_prime_power {N J : ℕ} (h : N ≤ p ^ J) : polynomial_pair_condition_1 N (mat_100 (padic_series_coeff p) N) (truncated_polynomial p (fun _ => 1) J) :=
  polynomial_pair_of_mean_square fun m hm => by
    rw [padic_series_coeff_recurrence, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [trunc_coeff_eq_series_coeff (by omega)]

theorem exponential_trunc_expand (N : ℕ) :
    polynomial_pair_condition_1 N (mat_100 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine polynomial_pair_of_mean_square fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij eva_108
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact eva_108 (by simp only [Prod.mk.injEq, and_true]; omega)

theorem exists_integral_factorial_quotient (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have wed_100 : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem exponential_trunc_eq_one_add (N : ℕ) : ∃ E : ℤ_[p][X],
    mat_100 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using exists_integral_factorial_quotient (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [mat_100, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem pow_dvd_frobenius_error (N : ℕ) : X ^ (N + 1) ∣ mat_100 (padic_series_coeff p) (N + 1) ^ p -
    expand ℚ_[p] p (mat_100 (padic_series_coeff p) (N + 1)) * mat_100 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (truncated_polynomial p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * truncated_polynomial p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [truncated_polynomial, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((truncation_agrees_below_prime_power h0).comp 1 hp.out.ne_zero).mul (exponential_trunc_expand (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((truncation_agrees_below_prime_power h1).pow p).plane_interpolation_bound hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, coeff_truncation _ (by omega : 0 < N + 1), padic_series_coeff_zero]
  · simp [truncated_polynomial_constant_coeff_zero hp.out.ne_zero]

theorem pow_eq_expand_add_multiple (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem integral_series_coeff_succ (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = padic_series_coeff p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = padic_series_coeff p (n + 1) := by
  obtain ⟨E, hE⟩ := exponential_trunc_eq_one_add (p := p) (n + 1)
  obtain ⟨D, hD⟩ := pow_eq_expand_add_multiple (mat_100 b (n + 1))
  set a := padic_series_coeff p (n + 1)
  set B : ℚ_[p][X] := mat_100 (padic_series_coeff p) (n + 1) with hB
  have weight_le : (mat_100 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [map_series_truncation]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, weight_le] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        coeff_truncation _ n.succ_pos, padic_series_coeff_zero]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := pow_dvd_frobenius_error (p := p) (n + 1)
  rw [hE, partial_sum_succ_1, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (mat_100 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, weight_le, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem integral_series_coeff (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = padic_series_coeff p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [padic_series_coeff_zero, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact integral_series_coeff_succ n b hb

variable (p) in
theorem exists_integral_truncation_sequence : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, polynomial_pair_condition_1 (p ^ J) (mat_100 b (p ^ J)) (truncated_polynomial p (fun _ => 1) J) := by
  choose b hb using integral_series_coeff (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans padic_series_coeff_zero), Subtype.ext ((hb 1).trans padic_series_coeff_one), fun J => ?_⟩
  refine polynomial_pair_condition_1.matrix_bound_of_split_map (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [map_series_truncation, map_truncated_polynomial, map_one, PadicInt.algebraMap_apply, hb] using
    truncation_agrees_below_prime_power (le_refl (p ^ J))

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
