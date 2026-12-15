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
  rw [dist_sq_eq_symm_integral, (closed_cone_projection_spec h hc z).2.1]
  ring

theorem projection_norm_mono (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) : isi_100 (proj 𝒦 z) ≤ isi_100 z :=
  (sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [norm_proj_sq_eq_sub_dist_sq h hc]; exact sub_le_self _ (sq_nonneg _))

omit [Had_100 X] in
theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem uniformization_weighted_bound (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  simpa [isi_100] using dist_translate_scaled_sum x y 0 0

theorem projection_integral_lower_bound (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (h_loc_1054 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * isi_100 g ^ 2 - κ * isi_100 g ≤ matrix_family_bilinear_form u g) : ϱ ^ 2 * isi_100 g ^ 2 - 2 * κ * ϱ * isi_100 g ≤ isi_100 (proj 𝒦 u) ^ 2 := by
  have up : matrix_family_bilinear_form u g ≤ isi_100 (proj 𝒦 u) * isi_100 g :=
    ((closed_cone_projection_spec h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _))
  rcases (matrix_norm_nonneg g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * isi_100 g - κ ≤ isi_100 (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * isi_100 g := by positivity
  rcases le_total (ϱ * isi_100 g) κ with hle | hle
  · nlinarith [sq_nonneg (isi_100 (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type}

theorem pairing_singleton_eq_integral (W : NormalizedMeasureAction K) : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := W.mass

theorem dist_normalized_eq_abs_shift (x : W.M.F) : dist x.exists_maximal_ideal_of_valuation x = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.dist_scalar_action (pairing_singleton_eq_integral W), abs_neg]

theorem dist_filtration_map_le_2 (Z : characteristic_locus → Γ) (x y : W.M.F) : dist (filtration_level_condition_bounded_filtration_map Z x) (filtration_level_condition_bounded_filtration_map Z y) ≤ dist x y := by
  simpa [filtration_level_condition_bounded_filtration_map] using (lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul x y

theorem bounded_filtration_map_mem (Z : characteristic_locus → Γ) (x : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z x) := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 x).1

theorem projection_zero_bounded_map (Z : characteristic_locus → Γ) {x : W.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (filtration_level_condition_bounded_filtration_map Z x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have fix : bou_100 Z (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation := fun g hg => by
    rw [Mri_100.exists_maximal_ideal_of_valuation, W.smul_eq_left_mul_matrix, W.permutation_scalar_action, ← W.smul_eq_left_mul_matrix, bounded_filtration_map_mem Z x g hg]
  have mab_100 : dist x (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation ≤ dist x (filtration_level_condition_bounded_filtration_map Z x) := by
    rw [dist_comm, dist_comm x]
    exact (dist_normalize_le_of_zero (pairing_singleton_eq_integral W) _ hx).1
  have e : (filtration_level_condition_bounded_filtration_map Z x).exists_maximal_ideal_of_valuation = filtration_level_condition_bounded_filtration_map Z x := eq_proj_of_dist_le ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) fix mab_100
  rw [← e, Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral W)]

theorem projector_value_le_add_dist {A : DenseRationalPlaceSystem} (u : A.M.F) : isi_100 (exi_148 u) ≤ |u.mul_volume_ball_le_lintegral_of_circle_average| := by
  obtain ⟨inv, self, -⟩ := closed_cone_projection_spec (X := A.M.F) isc_100.1 isc_100.2 u
  change matrix_family_bilinear_form u (exi_148 u) = isi_100 (exi_148 u) ^ 2 at self
  have exists_maximal_ideal_of_valuation : matrix_family_bilinear_form u.exists_maximal_ideal_of_valuation (exi_148 u) ≤ 0 := mem_polar_cone_of_action_eq_zero (Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral _) u) _ inv
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_left, self] at exists_maximal_ideal_of_valuation
  have mean : u.mul_volume_ball_le_lintegral_of_circle_average * (exi_148 u).mul_volume_ball_le_lintegral_of_circle_average ≤ |u.mul_volume_ball_le_lintegral_of_circle_average| * isi_100 (exi_148 u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Mri_100.abs_coordinate_le_norm (pairing_singleton_eq_integral _) _) (abs_nonneg _)
  rcases (matrix_norm_nonneg (exi_148 u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
