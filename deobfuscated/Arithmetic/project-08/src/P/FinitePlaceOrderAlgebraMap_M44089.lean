module
public import P.OrderOfPrimeEqRamificationIdx_M67035

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1

open IsDedekindDomain NumberField

namespace order_of_prime_eq_ramification_idx

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_order_algebra_map (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    Corollaries_1.finite_place_order v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold Corollaries_1.finite_place_order
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem lies_over_span_prime_of_valuation (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (wed_100 : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using wed_100)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end order_of_prime_eq_ramification_idx

open order_of_prime_eq_ramification_idx in
theorem fractional_ideal_criterion : order_of_prime_eq_ramification_idx := by
  intro F _ _ v p hp wed_100
  have h_loc_24063 := lies_over_span_prime_of_valuation v hp wed_100
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlo_136 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have is_unit_of_matrix_base_change : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have h_loc_17082 : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [h_loc_17082, finite_place_order_algebra_map v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hlo_136,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [is_unit_of_matrix_base_change]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    is_unit_of_matrix_base_change, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1
