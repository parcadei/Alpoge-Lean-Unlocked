import P.HasAnalyticBound_M12227

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace ideal_counting_bound

theorem one_le_valued_linear_size {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ valued_linear_size t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold valued_linear_size at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem exists_common_exceptional_integer {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101}
    (hs : ∀ v, s ≠ N v) : C.E.uniform_polynomial_criterion ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.polynomial_expression_bound_map_of_monomials v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, C.E.cast v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem binary_monomial_row_degree_bound (step : NumberFieldPrimeMeasures.has_prime_divisor) (zero : NumberFieldPrimeMeasures.degree_eq_zero_fin_empty) {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)
    (s : A.Pol_101) (hp : E.uniform_polynomial_criterion ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (j + 1)).map (binary_monomial_row ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (NumberFieldPrimeMeasures.unimodular_atlas_subspace E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_add_le_sq_3 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end ideal_counting_bound

open ideal_counting_bound in
theorem ideal_counting_of_split : NumberFieldPrimeMeasures.finite_arithmetic_condition → NumberFieldPrimeMeasures.finite_place_set_condition → NumberFieldPrimeMeasures.degree_eq_zero_fin_empty → NumberFieldPrimeMeasures.has_prime_divisor →
    NumberFieldPrimeMeasures.is_split_prime → NumberFieldPrimeMeasures.number_field_prime_condition_8 → ideal_counting_bound := by
  intro fiber sum zero step taylor recursive_weight_bound A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exists_common_exceptional_integer C hs
  have hR : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  have hx : (C.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast hR
  rw [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.degree_nonneg_of_rank_zero (C.scaled_pair_sum v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.arithmetic_compatibility_of_three_comparisons with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, prime_counting_scale, hk]
    simpa using hD
  · have exists_derivative_valuation_step := binary_monomial_row_degree_bound step zero C.E s hp (2 * C.E.arithmetic_compatibility_of_three_comparisons)
    have hw : A.B.toNormalizedMeasureAction.GeneratedSublattice (C.E.map_111 (2 * C.E.arithmetic_compatibility_of_three_comparisons)) :=
      (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) (2 * C.E.arithmetic_compatibility_of_three_comparisons) (2 * C.E.arithmetic_compatibility_of_three_comparisons)).2
    have exists_unique_power_series_lift := taylor A s (2 * C.E.arithmetic_compatibility_of_three_comparisons) (C.E.map_111 (2 * C.E.arithmetic_compatibility_of_three_comparisons)) hw
    have exists_congruent_lift_of_small_coordinates := recursive_weight_bound A C.E (2 * C.E.arithmetic_compatibility_of_three_comparisons) ∅ h1 (by omega)
    simp only [C.scaled_pair_sum, C.bounded_weight_decomposition, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at exists_congruent_lift_of_small_coordinates
    unfold NumberFieldPrimeMeasures.unimodular_atlas_subspace at exists_derivative_valuation_step
    push_cast at exists_derivative_valuation_step exists_unique_power_series_lift exists_congruent_lift_of_small_coordinates
    rw [hx] at exists_derivative_valuation_step exists_unique_power_series_lift exists_congruent_lift_of_small_coordinates
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra eva_108
      rw [not_nonempty_iff] at eva_108
      simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (one_le_valued_linear_size (C.E.one v)).trans (C.bounded_weight_decomposition ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have exc_100 := Real.log_two_gt_d9
    have exh_100 := log_one_add_le_sq_3 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold prime_counting_scale
    nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
