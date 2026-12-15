module
public import P.LocalWeightProd_M75727
public import P.PermutedDensityOperator_M02563
public import P.FiniteSupportPadicValRat_M10608

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

namespace IntegralFieldModel

variable {L : Type} [Field L] [NumberField L]

theorem valuation_exponent_mul (w : IntegralFieldRealization L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_pow_degree_le_of_total_degree_le w (a * b) = valuation_pow_degree_le_of_total_degree_le w a + valuation_pow_degree_le_of_total_degree_le w b := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem submodule_exponent_prod {ι : Type} (w : IntegralFieldRealization L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le w (∏ i ∈ s, f i) = ∑ i ∈ s, valuation_pow_degree_le_of_total_degree_le w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_pow_degree_le_of_total_degree_le]
  | insert a s is_unit_of_invertible_change ih =>
    rw [Finset.prod_insert is_unit_of_invertible_change, Finset.sum_insert is_unit_of_invertible_change,
      valuation_exponent_mul w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem submodule_exponent_eq_zero_of_not_dvd {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    valuation_pow_degree_le_of_total_degree_le w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have com_102 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [valuation_pow_degree_le_of_total_degree_le, com_102]

theorem exponent_nat_cast {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le w (n : L) = padicValNat q n * valuation_pow_degree_le_of_total_degree_le w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have ten_101 : valuation_pow_degree_le_of_total_degree_le w ((q : L) ^ k) = k * valuation_pow_degree_le_of_total_degree_le w (q : L) := by
    unfold valuation_pow_degree_le_of_total_degree_le
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, valuation_exponent_mul w (pow_ne_zero k tan_101) (Nat.cast_ne_zero.2 hm0), ten_101,
    submodule_exponent_eq_zero_of_not_dvd hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem submodule_exponent_rat_cast {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le w (r : L) = padicValRat q r * valuation_pow_degree_le_of_total_degree_le w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : valuation_pow_degree_le_of_total_degree_le w (r.num : L) = valuation_pow_degree_le_of_total_degree_le w (r.num.natAbs : L) := by
    unfold valuation_pow_degree_le_of_total_degree_le
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have height_ratio_le : valuation_pow_degree_le_of_total_degree_le w (r : L) = valuation_pow_degree_le_of_total_degree_le w (r.num : L) - valuation_pow_degree_le_of_total_degree_le w (r.den : L) := by
    rw [Rat.cast_def]
    unfold valuation_pow_degree_le_of_total_degree_le
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [height_ratio_le, habs, exponent_nat_cast hq hnum, exponent_nat_cast hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem submodule_exponent_ne_zero {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) : valuation_pow_degree_le_of_total_degree_le w (q : L) ≠ 0 := by
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have exh_100 := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 tan_101) one_ne_zero).2 hlt
  rw [WithZero.log_one] at exh_100
  unfold valuation_pow_degree_le_of_total_degree_le
  omega

variable [IsGalois ℚ L]

theorem sum_conjugate_valuation_eq_norm {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, exists_invariant_of_bounded_degree w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, valuation_pow_degree_le_of_total_degree_le w (g y) = padicValRat q (Algebra.norm ℚ y) * valuation_pow_degree_le_of_total_degree_le w (q : L) := by
    rw [← submodule_exponent_prod w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, submodule_exponent_rat_cast hq hN]
  have eva_108 : (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (submodule_exponent_ne_zero hq)
  rw [finsum_eq_sum_of_fintype]
  unfold exists_invariant_of_bounded_degree
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ eva_108]

theorem prime_ideal_vanishing_criterion (w : Nat.Primes → IntegralFieldRealization L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, exists_invariant_of_bounded_degree (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have h_loc_5629 : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, exists_invariant_of_bounded_degree (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, sum_conjugate_valuation_eq_norm (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (ideal_parameter_bound.PrimeSupport.finite_support_padic_val_rat hN).subset fun q hq h => hq (by simp [h])
  have hsum := (ideal_parameter_bound.PrimeSupport.has_sum_valuation_mul_log_prime hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr h_loc_5629, hsum]

theorem sum_neg_log_norm_conjugates (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end IntegralFieldModel

open IntegralFieldModel in
theorem number_field_galois_property : ideal_norm_condition_6 := by
  intro L _ _ _ w τ y hw hy
  unfold weighted_place_sum
  simp only [id]
  rw [prime_ideal_vanishing_criterion w hw hy, sum_neg_log_norm_conjugates τ hy, add_neg_cancel, zero_div]

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
