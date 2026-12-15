module
public import P.PolynomialBoundSpec_M16620

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

private lemma one_le_natural_radical (m : ℕ) : 1 ≤ naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma radical_mul_le_1 {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : naturalRadical_1 (m * k) ≤ naturalRadical_1 m * naturalRadical_1 k := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul hm hk, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma max_abs_zero_eq_one_of_coprime {a : ℤ} (hab : IsCoprime a 0) :
    max |(a : ℝ)| |((0 : ℤ) : ℝ)| = 1 := by
  have ha : |a| = 1 := by
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hab) with h | h <;> simp [h]
  simp only [Int.cast_zero, abs_zero]
  rw [← Int.cast_abs, ha]
  simp

private lemma one_le_max_abs_of_coprime {a b : ℤ} (hab : IsCoprime a b) :
    (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    exact (max_abs_zero_eq_one_of_coprime hab).ge
  · refine le_max_of_le_right ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb

private lemma exists_fourier_coeff_growth_bound (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), abs_zero]
    positivity

private lemma scaled_rpow_le_of_le_mul {M x y K r : ℝ} (hM : 1 ≤ M) (hxy : x ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (h : M ^ y ≤ K * r) : 1 / (K + 1) * M ^ x ≤ r := by
  have h1 : M ^ x ≤ (K + 1) * r := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le hM hxy]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

private lemma differential_exactness_one (f : ℤ[X]) (m : ℤ) : differential_exactness f m 1 = f.eval m := by
  simp only [differential_exactness, one_pow, mul_one, eval_eq_sum_range]

theorem successor_bound_of_integer_estimate {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) :
    joint_polynomial_bound_condition (fun e H n => K e H n + 1) := by
  intro f hf H n hH a b hab hF
  beta_reduce
  push_cast
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  set d : ℝ := (f.natDegree : ℝ)
  set k : ℝ := (K f.natDegree H n : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h_le_8055 : (1 : ℝ) ≤ naturalRadical_1 (differential_exactness f a b).natAbs := by exact_mod_cast one_le_natural_radical _
  by_cases hb : b = 0
  · subst hb
    rw [max_abs_zero_eq_one_of_coprime hab, Real.one_rpow]
    nlinarith
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have first_period_eq : 0 < M := one_pos.trans_le (one_le_max_abs_of_coprime hab)
  have hF' : (differential_exactness f a b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hF
  have admissible_forms_criterion : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have h1 := h f hf H n hH a b hab (mul_ne_zero hb hF)
  have h2 : (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) ≤ M * naturalRadical_1 (differential_exactness f a b).natAbs := by
    rw [Int.natAbs_mul]
    have spe_100 : ((naturalRadical_1 (b.natAbs * (differential_exactness f a b).natAbs) : ℕ) : ℝ) ≤
        (b.natAbs : ℝ) * naturalRadical_1 (differential_exactness f a b).natAbs := by
      exact_mod_cast (radical_mul_le_1 admissible_forms_criterion hF').trans (Nat.mul_le_mul_right _ (radical_le_self admissible_forms_criterion))
    refine spe_100.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _
  have h3 : M ^ (d - 1 - ε) = M ^ (d - 2 - ε) * M := by
    rw [show d - 1 - ε = (d - 2 - ε) + 1 by ring, Real.rpow_add first_period_eq, Real.rpow_one]
  have h4 : M ^ (d - 2 - ε) * M ≤ k * naturalRadical_1 (differential_exactness f a b).natAbs * M := by
    rw [← h3, mul_assoc, mul_comm _ M]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 := le_of_mul_le_mul_right h4 first_period_eq
  nlinarith

theorem integer_bound_of_uniform_estimate {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) :
    ternary_polynomial_bound_spec K := by
  intro f hf H n hH m hm hfm
  have exi_115 : differential_exactness f m 1 = f.eval m := differential_exactness_one f m
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  have key := h f hf H n hH m 1 isCoprime_one_right (by rw [exi_115, one_mul]; exact hfm)
  rwa [hmax, exi_115, one_mul] at key

theorem dedekind_property_of_integer_bound {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) : differential_exactness_dedekind_property := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_fourier_coeff_growth_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact scaled_rpow_le_of_le_mul (one_le_max_abs_of_coprime hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem dedekind_arithmetic_of_integer_bound {K : ℕ → ℕ → ℕ → ℕ} (h : joint_polynomial_bound_condition K) :
    separable_polynomial_radical_lower_bound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_fourier_coeff_growth_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact scaled_rpow_le_of_le_mul (one_le_max_abs_of_coprime hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem integrality_of_integer_bound {K : ℕ → ℕ → ℕ → ℕ} (h : ternary_polynomial_bound_spec K) :
    separable_polynomial_radical_lower_bound_1 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_fourier_coeff_growth_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun m hm hfm => ?_⟩
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact scaled_rpow_le_of_le_mul hm1 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h f hf H n hH m hm hfm)

end Corollaries_1
