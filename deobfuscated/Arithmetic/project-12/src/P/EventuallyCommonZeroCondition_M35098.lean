module

public import P.RationalBoundOfScaledAdjointPair_M40518
import P.MaskedCoefficientBot_M86432
import P.RatioMultiplierMono_M87874

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixMethods
open MetricCone DenseRationalPlaceSystem weighted_atlas_transform int_102.Sub
variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) {P : Nat.Primes} {E' E'' : Data_1 (A.res P).M k}

theorem valuation_ring_specialization_unique (h : E.IsValuationRingSpecialization P E') (h' : E.IsValuationRingSpecialization P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem compatible_valuation_bound (h : E.IsValuationRingSpecialization P E') : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2, Data_1.arithmetic_compatibility_of_three_comparisons]

theorem residue_polynomial_criterion (h : E.IsValuationRingSpecialization P E') {p : ℤ × ℤ} (hp : E'.uniform_polynomial_criterion (p.1, p.2)) : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [eventually_bounded_family_relation_of_mem_adjoin, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.exists_factorial_unit_threshold_of_std v 0 0 * p.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * p.2 = 0 := by
      simp only [Data_1.polynomial_expression_bound_map_of_monomials, E.cast, eventually_bounded_family_relation_of_mem_adjoin, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data_1.polynomial_expression_bound_map_of_monomials, h.1] using congrArg (Int.cast : ℤ → prime_field_alg_closure P) int

def local_derivation_defect (E' : Data_1 (A.res P).M k) (e : ℕ) : ℝ := Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)

theorem local_derivation_defect_nonneg (h : E.IsValuationRingSpecialization P E') (e : ℕ) : 0 ≤ local_derivation_defect E E' e :=
  sub_nonneg.2 (A.eventually_exists_bounded_ratio_multiplier_1 P (E.map_111 e) ▸ Fin_101.ratio_multiplier_mono (reduction_filtration_le E h e))

open Classical in
def eventually_common_zero_condition (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsValuationRingSpecialization P E' then ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), local_derivation_defect E h.choose (j + 1) else 0

theorem local_derivation_defect_range (h : E.IsValuationRingSpecialization P E') : eventually_common_zero_condition E P = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), local_derivation_defect E E' (j + 1) := by
  have ex : ∃ E', E.IsValuationRingSpecialization P E' := ⟨E', h⟩
  rw [eventually_common_zero_condition, dite_eq_left ex, valuation_ring_specialization_unique E ex.choose_spec h]

theorem common_zero_bound_nonneg (P : Nat.Primes) : 0 ≤ eventually_common_zero_condition E P := by
  rw [eventually_common_zero_condition]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => local_derivation_defect_nonneg E h.choose_spec _, le_rfl]

theorem integral_lift_estimate (d : SubspaceDegree A) (P : Nat.Primes) :
    eventually_common_zero_condition E P ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight P (differential_dependence_of_paired_bounds E (j + 1)) (rational_bound_of_scaled_adjoint_pair E (j + 1)) := by
  rw [eventually_common_zero_condition]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => place_weight_pair_bound E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem common_zero_quadratic_bound (h : E.IsValuationRingSpecialization P E') {p : ℚ × ℚ} {p' : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (E'.exi_107.exi_113 p') ^ 2 = isi_100 (E.exi_107.exi_113 p) ^ 2 + 2 * eventually_common_zero_condition E P := by
  have below := E.sum_bound_of_nonzero_pair hp
  have above := E'.sum_bound_of_nonzero_pair hp'
  simp only [compatible_valuation_bound E h, h.2.1, residue_map_preserves_invariants, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [local_derivation_defect_range E h, local_derivation_defect, Finset.sum_sub_distrib]
  linarith

theorem integral_matrix_average_bound (h : E.IsValuationRingSpecialization P E') (p : ℤ × ℤ) (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.map_111 e).map (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e))) ≤ local_derivation_defect E E' e := by
  have low := (A.relation_bound_map_int_matrix P (binary_monomial_row p e) (E.map_111 e)).1
  rw [show cast_int_matrix ℚ (binary_monomial_row p e) = binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e from map_binary_monomial_row (Int.castRingHom ℚ) p e,
    show cast_int_matrix (prime_field_alg_closure P) (binary_monomial_row p e) = binary_monomial_row ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) e from
      map_binary_monomial_row (Int.castRingHom (prime_field_alg_closure P)) p e] at low
  refine (Con_101.rel_antitone_right_1 _ low).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, local_derivation_defect, ← A.eventually_exists_bounded_ratio_multiplier_1 P (E.map_111 e), ← Fin_101.relative_rank_eq_sub (reduction_filtration_le E h e)]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)

theorem filtration_map_binary_row {K : Type} [Field K] {M : Fin_101.{0} K} (D : Data_1 M k) {p : K × K} (hp : D.uniform_polynomial_criterion p) (j : ℕ) :
    (D.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j) = (D.map_111 (j + 1)).map (binary_monomial_row p (j + 1)) := by
  have idx : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show (D.arithmetic_compatibility_of_three_comparisons - j : ℝ) = ((D.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.step_eq_map_binary_monomial hp]
  exact congrArg (fun e => (D.map_111 e).map (binary_monomial_row p e)) idx

theorem dist_eq_bilinear_expression (h : E.IsValuationRingSpecialization P E') {p : ℤ × ℤ} (hp' : E'.uniform_polynomial_criterion (p.1, p.2)) :
    dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition E P := by
  have hp := residue_polynomial_criterion E h hp'
  have hx : scale_radius_condition_1 (E'.exi_113 (p.1, p.2)) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (compatible_valuation_bound E h ▸ E'.fiber_value_eq_of_criterion hp' ▸ E'.integral_filtration_at_infty hp'.1)
  have hy : scale_radius_condition_1 (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_condition_map_residue P (scale_radius_one_iff.2 (E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1))
  have mean : (E'.exi_113 (p.1, p.2)).mul_volume_ball_le_lintegral_of_circle_average = (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hp, ← E'.fiber_value_eq_of_criterion hp', E.projection_weight_eq_sum_1 hp.1, E'.projection_weight_eq_sum_1 hp'.1]
    simp only [h.2.1, residue_map_preserves_invariants]
  have l1 : ∫ a, Con_101.rel ((E'.exi_113 (p.1, p.2)).step a) ((A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))).step a) ≤ eventually_common_zero_condition E P := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_int_ioc_eq_sum_range_reverse _ fun a => Con_101.rel ((E'.exi_113 (p.1, p.2)).step a) ((A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))).step a), local_derivation_defect_range E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_to_residue_field_step, filtration_map_binary_row E.toData_1 hp, ← compatible_valuation_bound E h, filtration_map_binary_row E' hp']
    exact integral_matrix_average_bound E h p _
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ))]

end PrimeMatrixMethods
end Ari_102
