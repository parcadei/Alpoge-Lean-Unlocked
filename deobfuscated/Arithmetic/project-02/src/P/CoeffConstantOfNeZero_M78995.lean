import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical LaurentSeries

namespace IntegerNatural

theorem coeff_constant_of_ne_zero {K : Type} [Field K] (c : K) {l : ℤ} (h : l ≠ 0) : (algebraMap K K⸨X⸩ c).coeff l = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end IntegerNatural

open IntegerNatural in
theorem finite_span_bound_of_counting (h : SpanCountingHypotheses) : FiniteSpanBounds.number_field_absolute_condition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν inertia_action_of_finite_order i J blo_104
  obtain ⟨⟨def_101, quotient_valuation_subring, ist_100⟩, -, mem, -, step⟩ := h.finite_span_bound K L W hW f m Q ν inertia_action_of_finite_order i
  have law := (h.finite_span_bound_2 K L (Q i) _).2 J blo_104
  generalize integral_mul_sum_sub_pow_eq_zero (Q i) f = u at *
  have u0 : u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at def_101
  have tendsto_inv_pow_at_top_zero : (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ist_100
  have reg : ∀ z ∈ absolute_value_subring_1 ν i, (Q i).1 z ≤ exp 0 := fun z hz => ((mem z).1 hz).2 _ (ν.centre i).symm
  have neg : ∀ z ∈ absolute_value_subring_1 ν i, ∀ l < 0, (J z).coeff l = 0 := fun z hz l hl =>
    ((law z).1 0).1 (reg z hz) l (by omega)
  have zero : ∀ z ∈ absolute_value_subring_1 ν i, (J z).coeff 0 = (Q i).ev z := fun z hz => by
    simpa using (law z).2.1 0 (reg z hz)
  have succ : ∀ z, ∀ l : ℤ, l ≠ 0 → (J z).coeff l = (J (integral_mul_sum_sub_pow_eq_zero (Q i) z / u)).coeff (l - 1) := fun z l hl => by
    rw [← (law _).2.2 1 (l - 1), zpow_one, div_mul_cancel₀ _ u0, sub_add_cancel, map_sub, J.commutes,
      HahnSeries.coeff_sub, coeff_constant_of_ne_zero _ hl, sub_zero]
  have int : ∀ n : ℕ, ∀ z ∈ absolute_value_subring_1 ν i, (J z).coeff n ∈ W := fun n => by
    induction n with
    | zero => exact fun z hz => (zero z hz).symm ▸ (step z hz).1
    | succ n ih =>
      intro z hz
      rw [succ z _ (by omega), Nat.cast_succ, add_sub_cancel_right]
      exact ih _ (step z hz).2.1
  intro z hz
  refine ⟨fun l => ?_, fun n => ?_⟩
  · rcases lt_or_ge l 0 with hl | hl
    · rw [neg z hz l hl]
      exact W.zero_mem
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
      exact int n z hz
  induction n generalizing z with
  | zero =>
    refine iff_of_true (fun l hl => ?_) (by simpa using (step z hz).2.2.1)
    rw [neg z hz l hl, map_zero]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨scale_by_seven_fifths, matrix_entry_mem_valuation_ring, -, exists_computable_phase_bound⟩ := step z hz
    by_cases ha : W.valuation ((Q i).ev z) < 1
    · have e : (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z = (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (integral_mul_sum_sub_pow_eq_zero (Q i) z / u) * (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error u := by
        have c := (ν.sum_abs_log_finite_places_le i).1.map_algebra_map_eq_algebra_map_residue ⟨_, scale_by_seven_fifths⟩
        rw [(residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨_, scale_by_seven_fifths⟩).2 ha), map_zero] at c
        rw [← ValuationExtensionWithFrame.reduce_prime_pow_mul _ ((mem _).1 matrix_entry_mem_valuation_ring).1 ((mem _).1 quotient_valuation_subring).1, div_mul_cancel₀ _ u0,
          ValuationExtensionWithFrame.red_sub _ ((mem _).1 hz).1 (((ν.sum_abs_log_finite_places_le i).1.above _).2 scale_by_seven_fifths), c, sub_zero]
      rw [e, map_mul, (ν.sum_abs_log_finite_places_le i).2.valuation_eq_exp_neg_valuation_exponent tendsto_inv_pow_at_top_zero, ist_100, Nat.cast_succ, neg_add, exp_add,
        mul_le_mul_iff_left₀ exp_pos, ← ih _ matrix_entry_mem_valuation_ring]
      refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
      · rcases lt_or_ge l 0 with h0 | h0
        · rw [neg _ matrix_entry_mem_valuation_ring l h0, map_zero]
          exact zero_lt_one
        · have := H (l + 1) (by omega)
          rwa [succ z _ (by omega), add_sub_cancel_right] at this
      · rcases eq_or_ne l 0 with rfl | h0
        · rwa [zero z hz]
        · rw [succ z l h0]
          exact H _ (by omega)
    · refine iff_of_false (fun H => ha (zero z hz ▸ H 0 (by omega))) fun H => ha (exists_computable_phase_bound.2 (H.trans_lt ?_))
      rw [← exp_zero, exp_lt_exp]
      omega

end w_arith.UniformTestBounds.FiniteSpanBounds
