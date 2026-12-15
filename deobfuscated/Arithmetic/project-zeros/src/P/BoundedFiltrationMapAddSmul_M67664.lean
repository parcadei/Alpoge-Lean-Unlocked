module

public import P.BoundedParameterSetOfLoc_M68071
public import P.DisjointAverageNormDistBounds_M28661
public import P.FlatUltrafilterModel_M04735
public import P.ZeroMemPolarCone_M19271
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.cartier_image_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable (A : DenseRationalPlaceSystem) {Γ Δ Θ : Type}

theorem polar_cone_parameter_bound {U : characteristic_locus → Γ} {V : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hU : Loc U) (hV : Loc V) (int_109 : Loc Z)
    (hUV : Indep U V) (h_loc_20441 : Indep (exi_114 Z U) V) {a x : A.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hxm : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : bou_100 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (lie_bracket_eq_zero_of_ne : 0 ≤ e') (h_le_936 : H U ≤ T) (analytic_polynomial_condition_94 : H V ≤ T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction V) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction V) ≤ e) (h_loc_7251 : matrix_family_bilinear_form a (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) ≤ e')
    (hei_109 : 0 ≤ matrix_family_bilinear_form a (witt_lift_matrix_condition A.toNormalizedMeasureAction U) + e') :
    matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.polar_cone_parameter_bound A.toNormalizedMeasureAction hU hV int_109 hUV h_loc_20441 ha (mem_polar_cone_of_action_eq_zero hxm) hx hΛ lie_bracket_eq_zero_of_ne h_le_936 analytic_polynomial_condition_94 hd h_loc_7251 hei_109

theorem fixed_parameter_height_bound {c : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hc : Loc c) (int_109 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hfix : bou_100 Z x') {e e' T : ℝ}
    (h_loc_1738 : H c ≤ T) (hna : isi_100 a ≤ 2 * Real.sqrt T) (hnx : isi_100 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) (x' ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) ≤ e) (hn : |isi_100 a ^ 2 - isi_100 x' ^ 2| ≤ e') :
    |matrix_family_bilinear_form a (witt_lift_matrix_condition A.toNormalizedMeasureAction c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.fixed_parameter_height_bound A.toNormalizedMeasureAction hc int_109 hZc ha hx' (mem_polar_cone_of_action_eq_zero hx') hfix h_loc_1738 hna hnx hd hn

theorem bounded_parameter_height_comparison {c : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hc : Loc c) (int_109 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hfix : bou_100 Z x') {e e' T : ℝ}
    (h_loc_1738 : H c ≤ T) (hna : isi_100 a ≤ 2 * Real.sqrt T) (hnx : isi_100 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) (x' ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) ≤ e) (hn : |isi_100 a ^ 2 - isi_100 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • witt_lift_matrix_condition A.toNormalizedMeasureAction c) (x' ⊞₂ ρ • witt_lift_matrix_condition A.toNormalizedMeasureAction c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_parameter_height_comparison A.toNormalizedMeasureAction hc int_109 hZc ha hx' (mem_polar_cone_of_action_eq_zero hx') hfix h_loc_1738 hna hnx hd hn hρ

theorem bounded_parameter_sum_estimate {X : characteristic_locus → Γ} {c : characteristic_locus → Δ} (hX : Loc X) (hc : Loc c) (h_loc_8274 : Indep X c)
    {x x' : A.M.F} (hxm : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_mem_339 : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : bou_100 X x) (hx' : bou_100 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • witt_lift_matrix_condition A.toNormalizedMeasureAction c) (x' ⊞₂ ρ • witt_lift_matrix_condition A.toNormalizedMeasureAction c) = dist x x' := by
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_parameter_sum_estimate A.toNormalizedMeasureAction hX hc h_loc_8274 (mem_polar_cone_of_action_eq_zero hxm) (mem_polar_cone_of_action_eq_zero h_mem_339)
    (mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hxm, h_mem_339, add_zero])) hx hx' ρ

theorem bounded_filtration_map_add_smul {X : characteristic_locus → Γ} {c : characteristic_locus → Δ} (hX : Loc X) (hc : Loc c) (h_loc_8274 : Indep X c)
    {x : A.M.F} (hxm : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : bou_100 X x) (ρ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map X (x ⊞₂ ρ • witt_lift_matrix_condition A.toNormalizedMeasureAction c) = x := by
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_filtration_map_add_smul A.toNormalizedMeasureAction hX hc h_loc_8274 (mem_polar_cone_of_action_eq_zero hxm) hx ρ

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.cartier_image_condition
