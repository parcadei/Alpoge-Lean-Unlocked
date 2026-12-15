module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial Filter Topology

private def moebius_weighted_polynomial_term (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * polynomial_complexity f (d ^ k) / (d : ℝ) ^ k

private lemma polynomial_complexity_le_modulus (f : ℤ[X]) (n : ℕ) : polynomial_complexity f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma finite_complexity_eq_polynomial_complexity (f : ℤ[X]) (n : ℕ) : Corollaries_1.four_term_relation.polynomial_residue_count f n = polynomial_complexity f n := rfl

private lemma prime_polynomial_zero (f : ℤ[X]) (k : ℕ) : moebius_weighted_polynomial_term f k 0 = 0 := by
  simp [moebius_weighted_polynomial_term]

private lemma sieve_weight_one (f : ℤ[X]) (k : ℕ) : moebius_weighted_polynomial_term f k 1 = 1 := by
  simp [moebius_weighted_polynomial_term, polynomial_complexity]

private lemma sieve_weight_mul_of_coprime (hM : root_count_multiplicative) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    moebius_weighted_polynomial_term f k (m * n) = moebius_weighted_polynomial_term f k m * moebius_weighted_polynomial_term f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : polynomial_complexity f ((m * n) ^ k) = polynomial_complexity f (m ^ k) * polynomial_complexity f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [moebius_weighted_polynomial_term, moebius_weighted_polynomial_term, moebius_weighted_polynomial_term, hμ, hρ]
  push_cast
  ring

private lemma sieve_weight_prime_power (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, moebius_weighted_polynomial_term f k (p ^ e) = 1 - (polynomial_complexity f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moebius_weighted_polynomial_term, polynomial_complexity, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have intertwine_transformed_operator : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [moebius_weighted_polynomial_term, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma ne_zero_of_separable_map {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma sieve_weight_zero_of_constant (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : moebius_weighted_polynomial_term f k d = 0 := by
  have exi_115 : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : polynomial_complexity f (d ^ k) = 0 := by
    simp only [polynomial_complexity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [exi_115, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [moebius_weighted_polynomial_term, hρ]

private lemma sieve_weight_decay (hR : prime_polynomial_condition_5) (hO : prime_factor_weight_bound) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (exists_weighted_homogeneous_monic_relation : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖moebius_weighted_polynomial_term f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf exists_weighted_homogeneous_monic_relation (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have h_le_2822 : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have h_loc_24617 : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [prime_polynomial_zero, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (polynomial_complexity f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (polynomial_complexity f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have ten_101 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, moebius_weighted_polynomial_term, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * polynomial_complexity f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [moebius_weighted_polynomial_term, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma summable_norm_sieve_weight (hR : prime_polynomial_condition_5) (hO : prime_factor_weight_bound) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖moebius_weighted_polynomial_term f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | exists_weighted_homogeneous_monic_relation
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [sieve_weight_zero_of_constant f (by omega) (ne_zero_of_separable_map hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := sieve_weight_decay hR hO hf exists_weighted_homogeneous_monic_relation hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma sieve_product_eq_prod_local_series (f : ℤ[X]) (k z : ℕ) :
    Corollaries_1.four_term_relation.polynomial_arithmetic_weight f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, moebius_weighted_polynomial_term f k (p ^ e) := by
  unfold Corollaries_1.four_term_relation.polynomial_arithmetic_weight Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [sieve_weight_prime_power f k (Finset.mem_filter.mp hp).2, Corollaries_1.four_term_relation.local_polynomial_bound, finite_complexity_eq_polynomial_complexity]

private lemma local_polynomial_bound_range (f : ℤ[X]) (k p : ℕ) :
    0 ≤ Corollaries_1.four_term_relation.local_polynomial_bound f k p ∧ Corollaries_1.four_term_relation.local_polynomial_bound f k p ≤ 1 := by
  rw [Corollaries_1.four_term_relation.local_polynomial_bound, finite_complexity_eq_polynomial_complexity]
  have h : (polynomial_complexity f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast polynomial_complexity_le_modulus f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (polynomial_complexity f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma antitone_sieve_product (f : ℤ[X]) (k : ℕ) : Antitone (Corollaries_1.four_term_relation.polynomial_arithmetic_weight f k) := by
  intro y z hyz
  unfold Corollaries_1.four_term_relation.polynomial_arithmetic_weight
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (local_polynomial_bound_range f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (local_polynomial_bound_range f k p).1) fun p _ => (local_polynomial_bound_range f k p).2)

theorem integer_ring_bound_of_prime_weights (hM : root_count_multiplicative) (hR : prime_polynomial_condition_5) (hO : prime_factor_weight_bound) : prime_ideal_estimate_1 := by
  intro f hf k hk
  have hfd : integer_polynomial_weight f k = ∑' d : ℕ, moebius_weighted_polynomial_term f k d := rfl
  have hlim : Tendsto (Corollaries_1.four_term_relation.polynomial_arithmetic_weight f k) atTop (𝓝 (integer_polynomial_weight f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (sieve_weight_one f k) (fun h => sieve_weight_mul_of_coprime hM f k h)
      (summable_norm_sieve_weight hR hO hf hk) (prime_polynomial_zero f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← sieve_product_eq_prod_local_series] using h
  have hinf := tendsto_atTop_ciInf (antitone_sieve_product f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (local_polynomial_bound_range f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end w_arith.FinitePolynomialEstimates
