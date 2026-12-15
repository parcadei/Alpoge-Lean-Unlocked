module
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.RestrictionConditionOfMeasurable_M42304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

theorem recursive_weight_estimate (hW : com_125.pri_102) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : coefficient_level_condition n y) (hgy : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U)) {η : scalar_extension_condition_1 p W.M} (hη : FixedResidueParameters S n U Z v y η)
    {w : scalar_extension_condition_1 p W.M} (hw : w.transcendental_parameter_condition) {z₀ : W.M.F}
    (hz₀ : matrix_family_bilinear_form z₀ (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z₀) η) :
    matrix_family_bilinear_form η w ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z₀ ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) w -
      TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) z₀ w := by
  have hT : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy hU.measurableSet hUI
  have height_pair_one : isi_100 (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) ^ 2 = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero y U) := by
    rw [← pairing_residue_weights S hT hT int_109 (some v)]
    show _ = matrix_family_bilinear_form (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v)
    unfold matrix_family_bilinear_form
    rw [dist_self]
    ring
  have hN : isi_100 (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) = isi_100 η := by
    have e : isi_100 (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) ^ 2 = isi_100 η ^ 2 := height_pair_one.trans hη.norm_sq_eq_step_sum.symm
    have h0 : 0 ≤ isi_100 (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) := dist_nonneg
    have h_loc_23187 : 0 ≤ isi_100 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have height_bound_scaled_monomial : TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) η + matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z₀) η ≤
      TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z₀ ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) η := by
    rw [binary_sum_comm z₀]
    exact TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z := theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have hlo_133 : TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) z₀ η ≤ matrix_family_bilinear_form z₀ (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) := by
    have := TranscendentalParameter.depth_weight_le_pairing (ξ := η) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : isi_100 η * isi_100 η ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z₀ ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) η -
      TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) z₀ η := by
    have := hη.norm_sq_eq_step_sum
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) = isi_100 η := by rw [dist_add_right_1, hN]
  have h_mem_2089 := TranscendentalParameter.recursive_weight_estimate (ξ := η) (η := w) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at h_mem_2089
  rcases (dist_nonneg : 0 ≤ isi_100 η).lt_or_eq with hpos | house_zero_2
  · exact le_of_mul_le_mul_left h_mem_2089 hpos
  · have hlt_103 : η = 0 := dist_eq_zero.1 house_zero_2.symm
    have exc_101 : theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v = 0 := dist_eq_zero.1 (hN.trans house_zero_2.symm)
    rw [hlt_103, exc_101, box_zero_eq_top, sub_self]
    simp [matrix_family_bilinear_form, isi_100, dist_comm]

theorem coefficient_expansion_denominator_bound (hW : com_125.pri_102) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : coefficient_level_condition n y) (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U)) (hgy : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U)) {η : scalar_extension_condition_1 p W.M}
    (hη : FixedResidueParameters S n U Z v y η) {w : scalar_extension_condition_1 p W.M} (hw : w.transcendental_parameter_condition) {z₀ : W.M.F}
    (hz₀ : matrix_family_bilinear_form z₀ (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z₀) η) :
    matrix_family_bilinear_form η w ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (z₀ ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) w - TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty z₀ w := by
  have hT : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy hU.measurableSet hUI
  have height_pair_one : isi_100 (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) ^ 2 = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero y U) := by
    rw [← pairing_residue_weights S hT hT int_109 none]
    show _ = matrix_family_bilinear_form (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z)
    unfold matrix_family_bilinear_form
    rw [dist_self]
    ring
  have hN : isi_100 (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) = isi_100 η := by
    have e : isi_100 (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) ^ 2 = isi_100 η ^ 2 := height_pair_one.trans hη.norm_sq_eq_step_sum.symm
    have h0 : 0 ≤ isi_100 (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) := dist_nonneg
    have h_loc_23187 : 0 ≤ isi_100 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have height_bound_scaled_monomial : TranscendentalParameter.estimate_of_single_depth_weight (OnePoint.infty) (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) η + matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z₀) η ≤
      TranscendentalParameter.estimate_of_single_depth_weight (OnePoint.infty) (z₀ ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) η := by
    rw [binary_sum_comm z₀]
    exact TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := OnePoint.infty) (z := signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (z' := z₀)
  have hcon := hη.recursive_weight_step hfy y hy hfy hgy
  have h_loc_15704 : η.exi_113 OnePoint.infty = signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z := by
    have h1 := TranscendentalParameter.depth_weight_le_pairing (ξ := η) (s := OnePoint.infty) (z := signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z)
    have h2 := TranscendentalParameter.integrality_invariant_under_modification_1 (ξ := η) (s := OnePoint.infty)
    have hip : matrix_family_bilinear_form (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (η.exi_113 OnePoint.infty) = (isi_100 (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) ^ 2 +
        isi_100 (η.exi_113 OnePoint.infty) ^ 2 - dist (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (η.exi_113 OnePoint.infty) ^ 2) / 2 := rfl
    have has_matrix_derivative_at_ratio : dist (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (η.exi_113 OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.norm_sq_eq_step_sum
      rw [h2] at hip
      nlinarith
    have hd : dist (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (η.exi_113 OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm has_matrix_derivative_at_ratio (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have hlo_133 : TranscendentalParameter.estimate_of_single_depth_weight (OnePoint.infty) z₀ η ≤ matrix_family_bilinear_form z₀ (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) := by
    have := TranscendentalParameter.depth_weight_le_pairing (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [h_loc_15704] at this
  have hΔ : isi_100 η * isi_100 η ≤ TranscendentalParameter.estimate_of_single_depth_weight (OnePoint.infty) (z₀ ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) η -
      TranscendentalParameter.estimate_of_single_depth_weight (OnePoint.infty) z₀ η := by
    have := hη.norm_sq_eq_step_sum
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) = isi_100 η := by rw [dist_add_right_1, hN]
  have h_mem_2089 := TranscendentalParameter.recursive_weight_estimate (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at h_mem_2089
  rcases (dist_nonneg : 0 ≤ isi_100 η).lt_or_eq with hpos | house_zero_2
  · exact le_of_mul_le_mul_left h_mem_2089 hpos
  · have hlt_103 : η = 0 := dist_eq_zero.1 house_zero_2.symm
    have exc_101 : signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z = 0 := dist_eq_zero.1 (hN.trans house_zero_2.symm)
    rw [hlt_103, exc_101, box_zero_eq_top, sub_self]
    simp [matrix_family_bilinear_form, isi_100, dist_comm]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory

