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
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem bounded_filtration_of_integral {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {r : ℕ} (h : is_bounded_integral_filtration z r) :
    z.BoundedFiltration r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem compatible_valuation_bound (h : E.IsValuationRingSpecialization P E') : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2]

theorem residue_polynomial_criterion (h : E.IsValuationRingSpecialization P E') {p : ℤ × ℤ} (hp : E'.uniform_polynomial_criterion (p.1, p.2)) : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
  obtain ⟨hp0, mat_106⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v wed_100 => mat_106 v ?_⟩
  · simp only [eventually_bounded_family_relation_of_mem_adjoin, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, eventually_bounded_family_relation_of_mem_adjoin, E.cast v, cast_int_matrix, Matrix.map_apply] at wed_100
    have hu : E.exists_factorial_unit_threshold_of_std v 0 0 * p.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * p.2 = 0 := by exact_mod_cast wed_100
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h.1 v, cast_int_matrix, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → prime_field_alg_closure P) hu

def local_derivation_defect (E' : Data_1 (A.res P).M k) (e : ℕ) : ℝ := Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)

theorem local_derivation_defect_nonneg (h : E.IsValuationRingSpecialization P E') (e : ℕ) : 0 ≤ local_derivation_defect E E' e :=
  sub_nonneg.2 (by simpa [A.eventually_exists_bounded_ratio_multiplier_1] using Fin_101.ratio_multiplier_mono (reduction_filtration_le E h e))

open Classical in
def eventually_common_zero_condition (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsValuationRingSpecialization P E' then ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), local_derivation_defect E h.choose (j + 1) else 0

theorem local_derivation_defect_range (h : E.IsValuationRingSpecialization P E') : eventually_common_zero_condition E P = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), local_derivation_defect E E' (j + 1) := by
  have hex : ∃ E'', E.IsValuationRingSpecialization P E'' := ⟨E', h⟩
  rw [eventually_common_zero_condition, dite_eq_left hex, valuation_ring_specialization_unique E hex.choose_spec h]

theorem common_zero_bound_nonneg (P : Nat.Primes) : 0 ≤ eventually_common_zero_condition E P := by
  unfold eventually_common_zero_condition
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => local_derivation_defect_nonneg E h.choose_spec (j + 1), le_rfl]

theorem integral_lift_estimate (d : SubspaceDegree A) (P : Nat.Primes) :
    eventually_common_zero_condition E P ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight P (differential_dependence_of_paired_bounds E (j + 1)) (rational_bound_of_scaled_adjoint_pair E (j + 1)) := by
  unfold eventually_common_zero_condition
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => place_weight_pair_bound E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem common_zero_quadratic_bound (h : E.IsValuationRingSpecialization P E') {p : ℚ × ℚ} {p' : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (E'.exi_107.exi_113 p') ^ 2 = isi_100 (E.exi_107.exi_113 p) ^ 2 + 2 * eventually_common_zero_condition E P := by
  have hE := E.sum_bound_of_nonzero_pair hp
  have hle_121 := E'.sum_bound_of_nonzero_pair hp'
  simp only [compatible_valuation_bound E h, h.2.1, DenseRationalPlaceSystem.residue_map_preserves_invariants, (A.res P).mass] at hle_121
  rw [A.mass] at hE
  simp only [local_derivation_defect_range E h, local_derivation_defect, Finset.sum_sub_distrib]
  linarith

theorem integral_matrix_average_bound (h : E.IsValuationRingSpecialization P E') (p : ℤ × ℤ) (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.map_111 e).map (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e))) ≤ local_derivation_defect E E' e := by
  have hq : cast_int_matrix ℚ (binary_monomial_row p e) = binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e := map_binary_monomial_row (Int.castRingHom ℚ) p e
  have hK : cast_int_matrix (prime_field_alg_closure P) (binary_monomial_row p e) = binary_monomial_row ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) e :=
    map_binary_monomial_row (Int.castRingHom (prime_field_alg_closure P)) p e
  rw [← hq, ← hK]
  refine (Con_101.rel_antitone_right_1 _ (A.relation_bound_map_int_matrix P _ _).1).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub]
  refine (ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)).trans_eq ?_
  rw [Fin_101.relative_rank_eq_sub (reduction_filtration_le E h e), A.eventually_exists_bounded_ratio_multiplier_1]
  rfl

theorem filtration_map_binary_row {K : Type} [Field K] {M : Fin_101.{0} K} (D : Data_1 M k) {p : K × K} (hp : D.uniform_polynomial_criterion p) (j : ℕ) :
    (D.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j) = (D.map_111 (j + 1)).map (binary_monomial_row p (j + 1)) := by
  have hc : ⌈((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j)⌉ = (D.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.arithmetic_compatibility_of_three_comparisons : ℤ) - j)
  rw [weighted_atlas_transform.Data_1.step_eq_map_binary_monomial D hp, show D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - j) = j + 1 by simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, hc]; omega]

theorem dist_eq_bilinear_expression (h : E.IsValuationRingSpecialization P E') {p : ℤ × ℤ} (hp' : E'.uniform_polynomial_criterion (p.1, p.2)) :
    dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition E P := by
  have hoff := residue_polynomial_criterion E h hp'
  have h_loc_4634 := compatible_valuation_bound E h
  have hxl : is_bounded_integral_filtration (E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))) E.arithmetic_compatibility_of_three_comparisons :=
    h_loc_4634 ▸ E'.fiber_value_eq_of_criterion hp' ▸ E'.integral_filtration_at_infty hp'.1
  have uniform_points_of_field_descent : is_bounded_integral_filtration (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) E.arithmetic_compatibility_of_three_comparisons :=
    E.fiber_value_eq_of_criterion hoff ▸ DenseRationalPlaceSystem.bounded_filtration_map_residue P (E.integral_filtration_at_infty hoff.1)
  have h_loc_21451 : Mri_100.mul_volume_ball_le_lintegral_of_circle_average (E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))) =
      Mri_100.mul_volume_ball_le_lintegral_of_circle_average (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) := by
    rw [DenseRationalPlaceSystem.residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hoff, E.projection_weight_eq_sum_1 hoff.1, ← E'.fiber_value_eq_of_criterion hp',
      E'.projection_weight_eq_sum_1 hp'.1]
    simp only [h.2.1, DenseRationalPlaceSystem.residue_map_preserves_invariants]
  have hxw := bounded_filtration_of_integral hxl
  have hyw := bounded_filtration_of_integral uniform_points_of_field_descent
  set x := E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))
  set y := A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) with hy
  have hsum : ∫ a, Con_101.rel (x.step a) (y.step a) ≤ eventually_common_zero_condition E P := by
    have h_loc_2841 := integral_step_eq_sum (f := fun a => Con_101.rel (x.step a) (y.step a)) one_pos
      (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, uniform_points_of_field_descent.1 a])
      (fun a ha => Con_101.ree_100 ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => Con_101.ree_100 ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at h_loc_2841
    rw [h_loc_2841.trans (sum_int_ioc_eq_sum_range_reverse E.arithmetic_compatibility_of_three_comparisons fun a => Con_101.rel (x.step a) (y.step a)), local_derivation_defect_range E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← h_loc_4634, filtration_map_binary_row E' hp' j, hy, DenseRationalPlaceSystem.map_to_residue_field_step, h_loc_4634, filtration_map_binary_row E.toData_1 hoff j]
    exact integral_matrix_average_bound E h p (j + 1)
  have hd := (Mri_100.second_moment_sub_le_integral_dist hxw hyw).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel h_loc_21451] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.arithmetic_compatibility_of_three_comparisons : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons)]

end PrimeMatrixMethods
end Ari_102
