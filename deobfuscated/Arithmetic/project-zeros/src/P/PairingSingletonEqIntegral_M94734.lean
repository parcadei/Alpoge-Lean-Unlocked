module

public import P.WittLevelRepresentationBound_M08541
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistNormalizeLeOfZero_M88122
import P.InfStepLeSumStep_M77897
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X}
theorem norm_proj_sq_eq_sub_dist_sq (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    isi_100 (proj 𝒦 z) ^ 2 = isi_100 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (closed_cone_projection_spec h hc z).2.1
  rw [MetricCone.matrix_family_bilinear_form] at e
  linarith
theorem projection_norm_mono (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) : isi_100 (proj 𝒦 z) ≤ isi_100 z :=
  by nlinarith [norm_proj_sq_eq_sub_dist_sq h hc z, matrix_norm_nonneg z, matrix_norm_nonneg (proj 𝒦 z)]
omit [Had_100 X] in
theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  unfold MetricCone.isi_100
  linarith [dist_triangle x y 0]
theorem uniformization_weighted_bound (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y :=
  by nlinarith [norm_add_sq_1 x y, (abs_le.1 (abs_bilinear_form_le_1 x y)).2, matrix_norm_nonneg x, matrix_norm_nonneg y]
theorem projection_integral_lower_bound (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (h_loc_1054 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * isi_100 g ^ 2 - κ * isi_100 g ≤ matrix_family_bilinear_form u g) :
    ϱ ^ 2 * isi_100 g ^ 2 - 2 * κ * ϱ * isi_100 g ≤ isi_100 (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((closed_cone_projection_spec h hc u).2.2.1 g hg).trans
    (abs_le.1 (abs_bilinear_form_le_1 (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l h_loc_1054, sq_nonneg (isi_100 (proj 𝒦 u) - ϱ * isi_100 g)]

end Cone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type}
theorem pairing_singleton_eq_integral (W : NormalizedMeasureAction K) : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := W.mass
theorem dist_normalized_eq_abs_shift (x : W.M.F) : dist x.exists_maximal_ideal_of_valuation x = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  have e := Mri_100.dist_sq_eq_base_add_coord_sq (pairing_singleton_eq_integral W) x.exists_maximal_ideal_of_valuation x
  rw [Mri_100.valuation_projection_idem (pairing_singleton_eq_integral W), dist_self, Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem dist_filtration_map_le_2 (Z : characteristic_locus → Γ) (x y : W.M.F) : dist (filtration_level_condition_bounded_filtration_map Z x) (filtration_level_condition_bounded_filtration_map Z y) ≤ dist x y := by
  simpa [filtration_level_condition_bounded_filtration_map] using (lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul x y
theorem bounded_filtration_map_mem (Z : characteristic_locus → Γ) (x : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z x) :=
  (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 x).1
theorem projection_zero_bounded_map (Z : characteristic_locus → Γ) {x : W.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (filtration_level_condition_bounded_filtration_map Z x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hm := pairing_singleton_eq_integral W
  have fix : bou_100 Z (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation := fun g hg =>
    congrArg (fun y : W.M.F => y.represents_ultralimit_scalar_action (-(filtration_level_condition_bounded_filtration_map Z x).mul_volume_ball_le_lintegral_of_circle_average)) (bounded_filtration_map_mem Z x g hg)
  have e₁ := Mri_100.dist_sq_eq_base_add_coord_sq hm x (filtration_level_condition_bounded_filtration_map Z x)
  have e₂ := Mri_100.dist_sq_eq_base_add_coord_sq hm x (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation
  rw [Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm] at e₂
  have d : dist x (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation ≤ dist x (filtration_level_condition_bounded_filtration_map Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (filtration_level_condition_bounded_filtration_map Z x).mul_volume_ball_le_lintegral_of_circle_average]) dist_nonneg).2
  have e : (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation = filtration_level_condition_bounded_filtration_map Z x := eq_proj_of_dist_le ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) fix d
  rw [← e]
  exact Mri_100.filtration_invariant_eq_zero hm _
theorem projector_value_le_add_dist {A : DenseRationalPlaceSystem} (u : A.M.F) : isi_100 (exi_148 u) ≤ |u.mul_volume_ball_le_lintegral_of_circle_average| := by
  have hm := pairing_singleton_eq_integral A.toNormalizedMeasureAction
  obtain ⟨mem, self, -⟩ := closed_cone_projection_spec (isc_100 (X := A.M.F)).1 isc_100.2 u
  change matrix_family_bilinear_form u (exi_148 u) = isi_100 (exi_148 u) ^ 2 at self
  have c : (exi_148 u).exists_maximal_ideal_of_valuation = 0 := A.fixed_point_component_zero _ fun g => mem g
  have n := Mri_100.centered_norm_sq hm (exi_148 u)
  have i := Mri_100.bilinear_form_centered hm u (exi_148 u)
  rw [c, MetricCone.prime_local_map_zero] at n
  rw [c, bilinear_form_zero_right] at i
  have a := (pow_left_inj₀ (abs_nonneg (exi_148 u).mul_volume_ball_le_lintegral_of_circle_average) (matrix_norm_nonneg (exi_148 u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.mul_volume_ball_le_lintegral_of_circle_average (exi_148 u).mul_volume_ball_le_lintegral_of_circle_average, le_abs_self (u.mul_volume_ball_le_lintegral_of_circle_average * (exi_148 u).mul_volume_ball_le_lintegral_of_circle_average), matrix_norm_nonneg (exi_148 u),
    abs_nonneg u.mul_volume_ball_le_lintegral_of_circle_average]

end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
