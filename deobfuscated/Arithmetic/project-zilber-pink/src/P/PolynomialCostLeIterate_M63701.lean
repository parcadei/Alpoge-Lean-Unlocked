module

public import P.ExistsValuationAdaptedCoordinates_M47342
import P.ObservableFiltrationHypotheses_M24916
import P.MaskedCoefficientBot_M86432
import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixEstimates
open MetricCone DenseRationalPlaceSystem weighted_atlas_transform
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem step_measure_of_coprime (hp : IsCoprime p.1 p.2) : d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) =
    ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -d.deg ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have h0 := eventually_ne_zero_mod_prime ℚ hp
  rw [← d.log_triv_eq_degree, d.divisor_weight_eq_neg_sum (y := E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) _ (weight_parity_of_ne_zero _ E.fin h0) (E.integral_filtration_at_infty h0),
    PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse E.arithmetic_compatibility_of_three_comparisons fun a => d.local_divisor_weight_1 (LocalDivisorSpaces.triv A) ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.trivial_divisor_degree]

theorem constant_radius_family_estimate (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : CompatibleValuationFamily E P) :
    dist (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.1.exi_107.exi_113 (p.1, p.2)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
        Con_101.is_term_conditional_prod (A.red P ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)))
          ((E'.1.exi_107.exi_113 (p.1, p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  set x := A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))
  set y := E'.1.exi_107.exi_113 (p.1, p.2)
  have hx : scale_radius_condition_1 x 1 E.arithmetic_compatibility_of_three_comparisons := scale_radius_condition_map_residue P (scale_radius_one_iff.2 (E.integral_filtration_at_infty (eventually_ne_zero_mod_prime ℚ hp)))
  have hy : scale_radius_condition_1 y 1 E.arithmetic_compatibility_of_three_comparisons := compatible_valuation_bound E E' ▸ scale_radius_one_iff.2 (E'.1.integral_filtration_at_infty (eventually_ne_zero_mod_prime _ hp))
  have mean : x.mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [DenseRationalPlaceSystem.residue_map_preserves_invariants, E.projection_weight_eq_sum_1 (p := eventually_bounded_family_relation_of_mem_adjoin p) (eventually_ne_zero_mod_prime ℚ hp),
      E'.1.projection_weight_eq_sum_1 (eventually_ne_zero_mod_prime _ hp)]
    simp only [E'.2.2.1, DenseRationalPlaceSystem.residue_map_preserves_invariants]
  have int := integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (f := fun a => Con_101.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.exists_computable_growth_exponent.low a (by linarith), hy.exists_computable_growth_exponent.low a (by linarith), Con_101.rel])
    (fun a ha => by
      simp [hx.exists_computable_growth_exponent.high a (by linarith), hy.exists_computable_growth_exponent.high a (by linarith), Con_101.rel])
  have key := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  simp only [Mri_100.integral_abs_sub_eq_twice_rel mean, int, one_mul, mul_one] at key
  rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse E.arithmetic_compatibility_of_three_comparisons fun a => Con_101.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.arithmetic_compatibility_of_three_comparisons * 2 = 4 * E.arithmetic_compatibility_of_three_comparisons by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => Con_101.rel_le_controlled_product _ _) (by positivity))

theorem polynomial_cost_le_iterate {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.arithmetic_compatibility_of_three_comparisons * hom_congruence_of_trace_nondegenerate d E C₀ p) ≤ d.unimodular_tuple_pair_height_weight C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.degree_nonneg_of_rank_zero (E.fin v)
  have hh := ht_nonneg_of_number_field p
  have hR : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have h_lt_952 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.arithmetic_compatibility_of_three_comparisons : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [hom_congruence_of_trace_nondegenerate, exists_valuation_adapted_coordinates, SubspaceDegree.unimodular_tuple_pair_height_weight]
  nlinarith [mul_le_mul_of_nonneg_left h_lt_952 (by positivity : 0 ≤ C₀ * E.arithmetic_compatibility_of_three_comparisons ^ 3 * (2 * E.arithmetic_compatibility_of_three_comparisons + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem exists_prime_weight_error {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (recursive_weight_bound : d.degree_and_prime_error_bounds C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ d.unimodular_tuple_pair_height_weight C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.unimodular_tuple_pair_height_weight C E p) ∧
      ∀ P (E' : Data_1 (A.res P).M k), E.IsValuationRingSpecialization P E' →
        dist (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_107.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.arithmetic_compatibility_of_three_comparisons then (coprime_pair_bound d E recursive_weight_bound hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), PrimeDegreeBounds d ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))
      (fun P (E' : CompatibleValuationFamily E P) => (E'.1.exi_107.exi_113 (p.1, p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) (ε j) (hom_congruence_of_trace_nondegenerate d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (coprime_pair_bound d E recursive_weight_bound hp hj).choose_spec
  have total := polynomial_cost_le_iterate d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), hom_congruence_of_trace_nondegenerate d E C₀ p = 2 * E.arithmetic_compatibility_of_three_comparisons * hom_congruence_of_trace_nondegenerate d E C₀ p := by simp
  have hD : d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * hom_congruence_of_trace_nondegenerate d E C₀ p :=
    step_measure_of_coprime d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).neg_degree_le_of_prime_bounds
  have h_loc_8654 : 0 ≤ d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) := d.degree_nonneg_of_rank_zero (weight_parity_of_ne_zero _ E.fin (eventually_ne_zero_mod_prime ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' hle_121 => (constant_radius_family_estimate E hp ⟨E', hle_121⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).bound_of_disjoint_prime_supports s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).mab_100 P ⟨E', hle_121⟩) (by positivity)

end PrimeMatrixEstimates
end Ari_102
