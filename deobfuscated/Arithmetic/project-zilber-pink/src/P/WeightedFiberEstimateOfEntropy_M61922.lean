module
public import P.ExistsIterateCloseToConstant_M47972
public import P.DistResidueMapLe_M30227
public import P.BoundedParameterSetOfLoc_M68071
import P.FinsetSumMemCone_M52545
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.WeightedFiberEstimate.smul {x : w.A.M.F} {R B e : ℝ} (h : w.WeightedFiberEstimate x R B e) (c : ℝ≥0) :
    w.WeightedFiberEstimate (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul w.exists_bihomogeneous_coordinates c, ?_⟩
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem FlatUltrafilterModel.WeightedFiberEstimate.g {x : w.A.M.F} {R B e : ℝ} (h : w.WeightedFiberEstimate x R B e) (g : residue_coordinate_space) : w.WeightedFiberEstimate (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, hy.g w.exists_bihomogeneous_coordinates g, by rw [_root_.dist_smul]; exact hd⟩

theorem galois_fiber_estimate {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : isi_100 (w.A.F x) ≤ N) : w.WeightedFiberEstimate (w.A.F x) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  set z := w.A.F x
  have h_loc_8439 : z.mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants hx).1
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have lie_103 : 0 < N := by linarith
  have h_ne_zero_861 : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, h_ne_zero_861⟩
  have h_mem_925 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, h_mem_925]; positivity
  set u := (z.modular_transition (e / 4) 0 hδ).prime_weight_bound_of_uniform_estimate a
  obtain ⟨hfin, hD⟩ := w.exists_bihomogeneous_coordinates.differential_height_data_of_coordinates_2 x (e / 4) 0 hδ a hx
  have h1 : dist u (z.prime_weight_bound_of_uniform_estimate a) ≤ e / 4 := by
    have hl := (Mri_100.lipschitz_scaled_projection a).dist_le_mul (z.modular_transition (e / 4) 0 hδ) z
    have hr := Mri_100.dist_discretization_le hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.prime_weight_bound_of_uniform_estimate a) ≤ dist (z.modular_transition (e / 4) 0 hδ) z := hl
      _ = dist z (z.modular_transition (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.prime_weight_bound_of_uniform_estimate a) ≤ 4 * e / 7 := by
    have hc := (integrable_of_eventual_residue_model (W := w.A.toNormalizedMeasureAction) hx).dist_sq_approx_le_pow hn ha0 (k := 2) (by norm_num)
    have wed_100 : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [h_mem_925]; field_simp; ring
    rw [wed_100] at hc
    nlinarith [dist_nonneg (x := z) (y := z.prime_weight_bound_of_uniform_estimate a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.prime_weight_bound_of_uniform_estimate a) + dist (z.prime_weight_bound_of_uniform_estimate a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.prime_weight_bound_of_uniform_estimate a) z]; linarith
  obtain ⟨hc1, nor_101⟩ := dist_normalize_le_of_zero hm u h_loc_8439
  have h_loc_4200 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.exists_maximal_ideal_of_valuation, (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates hfin (filtration_level_of_weight_bound a _)).mono ?_ ?_, ?_⟩
  · rw [h_mem_925]
    have : |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ e := by linarith
    have hlo_156 : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : isi_100 z + e / 4 ≤ N + 1 := by linarith
    nlinarith
  · linarith

theorem weighted_fiber_estimate_of_entropy {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.WeightedFiberEstimate (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hn : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ N := by
    have h2 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) int_109
    have h0 := matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
    nlinarith
  exact galois_fiber_estimate w (eventual_residue_model_of_local int_109) hN he he1 hn

theorem nilpotent_counterexample_bound (B : FilteredNilpotentGenerators) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ≤ N) :
    w.WeightedFiberEstimate (B.exi_106 w.A.toNormalizedMeasureAction) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hneg : B.exi_106 w.A.toNormalizedMeasureAction = B.g • w.A.F (configuration_space.finite_family_element ⊤ B.I) := rfl
  have hg : isi_100 (B.g • w.A.F (configuration_space.finite_family_element ⊤ B.I)) = isi_100 (w.A.F (configuration_space.finite_family_element ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.A.F (configuration_space.finite_family_element ⊤ B.I)) (0 : w.A.M.F)
    rw [pri_109] at h
    exact h
  have hn' : isi_100 (w.A.F (configuration_space.finite_family_element ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact FlatUltrafilterModel.WeightedFiberEstimate.g w (galois_fiber_estimate w (eventual_residue_model_top B.I) hN he he1 hn') B.g

theorem restriction_commutes_with_iteration (P : Nat.Primes) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j} (int_109 : joint_observable_condition Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.A.map_105 P (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction Z t) = exists_iterate_close_to_constant (w.A.res P) Z t := by
  classical
  set W := w.A.toNormalizedMeasureAction
  set ζ := exists_iterate_close_to_constant W Z t
  set μ := exists_iterate_close_to_constant (w.A.res P) Z t
  have h_le_4909 : ∃ α : ℚ, α ≠ 0 ∧ α ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hKP : ∃ α : prime_field_alg_closure P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have hζ : isi_100 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← pairing_self_eq_norm_sq]; exact bilinear_form_convex_lifts W h_le_4909 int_109 hL t t
  have hμ : isi_100 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← pairing_self_eq_norm_sq]; exact bilinear_form_convex_lifts (w.A.res P) hKP int_109 hL t t
  have hj : ∀ j, matrix_family_bilinear_form ζ (witt_lift_matrix_condition W (Z j)) = t j * H (Z j) := by
    intro j
    have h := bilinear_form_convex_lifts W h_le_4909 int_109 hL t (Pi.single j 1)
    rw [iterate_single, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ matrix_family_bilinear_form (w.A.map_105 P ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * matrix_family_bilinear_form ζ (witt_lift_matrix_condition W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * matrix_family_bilinear_form (w.A.map_105 P ζ) (w.A.map_105 P (witt_lift_matrix_condition W (Z j))) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (DenseRationalPlaceSystem.pairing_le_residue_pairing P _ _) (t j).coe_nonneg
      _ = ∑ j, matrix_family_bilinear_form (w.A.map_105 P ζ) (t j • witt_lift_matrix_condition (w.A.res P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [residue_map_valuation_matrix P (hL j), matrix_family_bilinear_form_smul_right]
      _ ≤ matrix_family_bilinear_form (w.A.map_105 P ζ) μ := sum_bilinear_form_le _ _ _
  have hd : dist (w.A.map_105 P ζ) μ ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_symm_integral, DenseRationalPlaceSystem.integrality_test_map_residue, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.A.map_105 P ζ) (y := μ)])

end com_125
