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

theorem step_measure_of_coprime (hp : IsCoprime p.1 p.2) :
    d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -d.deg ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have ne := eventually_ne_zero_mod_prime ℚ hp
  have sum := d.divisor_weight_eq_neg_sum (LocalDivisorSpaces.triv A) (weight_parity_of_ne_zero E.toData_1 E.fin ne) (E.integral_filtration_at_infty ne)
  simp only [d.log_triv_eq_degree, d.trivial_divisor_degree] at sum
  rw [Finset.sum_neg_distrib, ← PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _ fun a => d.deg ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step a)]
  exact sum

theorem constant_radius_family_estimate (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : CompatibleValuationFamily E P) :
    dist (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.1.exi_107.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      Con_101.is_term_conditional_prod (A.red P ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))) ((E'.1.exi_107.exi_113 (p.1, p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have ne : eventually_bounded_family_relation_of_mem_adjoin p ≠ 0 := eventually_ne_zero_mod_prime ℚ hp
  have ne' := eventually_ne_zero_mod_prime (prime_field_alg_closure P) hp
  have hx : scale_radius_condition_1 (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) 1 E.arithmetic_compatibility_of_three_comparisons := scale_radius_condition_map_residue P (scale_radius_one_iff.2 (E.integral_filtration_at_infty ne))
  have hy : scale_radius_condition_1 (E'.1.exi_107.exi_113 (p.1, p.2)) 1 E.arithmetic_compatibility_of_three_comparisons := scale_radius_one_iff.2 (compatible_valuation_bound E E' ▸ E'.1.integral_filtration_at_infty ne')
  have mean : (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))).mul_volume_ball_le_lintegral_of_circle_average = (E'.1.exi_107.exi_113 (p.1, p.2)).mul_volume_ball_le_lintegral_of_circle_average := by
    simp only [E.projection_weight_eq_sum_1 ne, E'.1.projection_weight_eq_sum_1 ne', E'.2.2.1, residue_map_preserves_invariants]
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _ fun a =>
    Con_101.rel ((A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))).step a) ((E'.1.exi_107.exi_113 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact Con_101.rel_le_controlled_product _ _

theorem polynomial_cost_le_iterate {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.arithmetic_compatibility_of_three_comparisons * hom_congruence_of_trace_nondegenerate d E C₀ p) ≤ d.unimodular_tuple_pair_height_weight C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.degree_nonneg_of_rank_zero (E.fin v)
  have hh := ht_nonneg_of_number_field p
  have hL : 0 ≤ Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1))
  rw [SubspaceDegree.unimodular_tuple_pair_height_weight, hom_congruence_of_trace_nondegenerate, exists_valuation_adapted_coordinates]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (PrimeMatrixMethods.one_le_height_3 E hR)
  have hR' : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h_le_2900 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) = L₀, Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) = L,
    ht p = h at *
  generalize (E.arithmetic_compatibility_of_three_comparisons : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem exists_prime_weight_error {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (recursive_weight_bound : d.degree_and_prime_error_bounds C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ d.unimodular_tuple_pair_height_weight C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.unimodular_tuple_pair_height_weight C E p) ∧
      ∀ P (E' : Data_1 (A.res P).M k), E.IsValuationRingSpecialization P E' →
        dist (A.map_105 P (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_107.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * err P := by
  choose! ε polynomial_and_ideal_conditions using fun j (hj : j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) => coprime_pair_bound d E recursive_weight_bound hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f j ≤ hom_congruence_of_trace_nondegenerate d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f j ≤ d.unimodular_tuple_pair_height_weight C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [polynomial_cost_le_iterate d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (polynomial_and_ideal_conditions j hj).nonneg P), fun s => ?_,
    fun P E' h => (constant_radius_family_estimate E hp ⟨E', h⟩).trans ?_⟩
  · have exists_equal_valuation_of_sum_eq_zero := total fun j hj => (polynomial_and_ideal_conditions j hj).neg_degree_le_of_prime_bounds
    rw [← step_measure_of_coprime d E hp] at exists_equal_valuation_of_sum_eq_zero
    linarith [d.degree_nonneg_of_rank_zero (weight_parity_of_ne_zero E.toData_1 E.fin (show eventually_bounded_family_relation_of_mem_adjoin p ≠ 0 from eventually_ne_zero_mod_prime ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (polynomial_and_ideal_conditions j hj).bound_of_disjoint_prime_supports s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (polynomial_and_ideal_conditions j hj).mab_100 P ⟨E', h⟩

end PrimeMatrixEstimates
end Ari_102
