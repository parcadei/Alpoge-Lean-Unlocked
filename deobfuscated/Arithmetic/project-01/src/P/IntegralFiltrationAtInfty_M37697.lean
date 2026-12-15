import P.UnimodularTupleDegreeLowerBound_M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_log_weight_bound
variable {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem generated_sublattice_of_unimodular (e : ℕ) : A.B.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem weight_parity_transform (h₀ : E.uniform_polynomial_criterion (0, 1)) : A.type_a_weight_parity_condition (E.exi_113 (0, 1)) := by
  rw [← E.fiber_value_eq_of_criterion h₀]
  refine ⟨(E.finite_range_level_models.image (·.exi_113 (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, E.fiber_eq_map_binary_monomial_1 _ h₀.1]
  exact int_102.GeneratedSublattice.map _ (E.generated_polynomial_filtrations (fun v => (E.fin v).2) _ _).1

theorem integral_filtration_at_infty (h₀ : E.uniform_polynomial_criterion (0, 1)) : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons :=
  E.fiber_value_eq_of_criterion h₀ ▸ E.integral_filtration_at_infty h₀.1

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    have : (E.exists_factorial_unit_threshold_of_std v i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem sum_log_bounds_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * scaled_observable_preserves_invariant_tensors (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_le_7456 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_le_7456
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [scaled_observable_preserves_invariant_tensors]
  push_cast at this ⊢
  linarith

theorem sum_shifted_steps_eq_sum_integer_steps (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.finrank_adjoin_le_card_of_galois_labels (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.finrank_adjoin_le_card_of_galois_labels (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end prime_log_weight_bound

open prime_log_weight_bound in
theorem finite_number_field_estimate_1 (h_loc_22189 : successor_degree_estimate) (h_loc_3106 : unimodular_tuple_degree_lower_bound) (h_loc_2605 : number_field_prime_decomposition_condition) : prime_log_weight_bound := by
  intro A k E h₀ s
  have hD := h_loc_2605 A _ E.arithmetic_compatibility_of_three_comparisons (weight_parity_transform E h₀) (integral_filtration_at_infty E h₀)
  have lhs : ∑ ℓ ∈ s, local_tuple_weight A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ := by
    simp only [local_tuple_weight, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.degree_nonneg_of_rank_zero (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have hlo_133 : A.D (E.exi_113 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hlo_133, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
        ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1))) + A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) +
            4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := fun e he => by
      have step := h_loc_22189 A E h₀ s e
      have height_margin_inequality : scaled_observable_preserves_invariant_tensors (2 * e + 2) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := integral_bound_mono_1 (by have := Finset.mem_range.1 he; omega)
      linarith
    have valuation_sub_le_of_successive_bounds : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1))) =
        A.dg.deg (E.map_111 0) - A.dg.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) =
        -A.D (E.exi_113 (0, 1)) := by
      rw [sum_shifted_steps_eq_sum_integer_steps, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, valuation_sub_le_of_successive_bounds, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have recursive_weight_bound := h_loc_3106 A E (2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) hR
    rw [Finset.sum_neg_distrib] at recursive_weight_bound
    have top := A.dg.nonpos _ (generated_sublattice_of_unimodular E 0)
    have hH := one_le_height_3 E hR
    have height_margin_inequality := sum_log_bounds_le hR hH
    have exh_100 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := mul_nonneg (by positivity) exh_100
    nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
