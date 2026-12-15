module

public import P.FinrankAdjoinLeCardOfGaloisLabels_M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {A B C A' B' G L Y : EquivariantVectorCovectorFamily a}

theorem theta_transformation_smul_left (h : theta_transformation_law A B) (s : ℝ≥0) : theta_transformation_law (s • A) B := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.smul s 1

theorem theta_transformation_smul (h : theta_transformation_law A B) (s : ℝ≥0) : theta_transformation_law A (s • B) := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.smul 1 s

theorem inv_smul_smul_family {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantVectorCovectorFamily a) : s⁻¹ • s • A = A := by
  rw [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ hs, EquivariantVectorCovectorFamily.one_smul_family]

theorem smul_inv_smul_family {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantVectorCovectorFamily a) : s • s⁻¹ • A = A := by
  rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_inv_cancel₀ hs, EquivariantVectorCovectorFamily.one_smul_family]

theorem theta_transformation_of_smul {s : ℝ≥0} (hs : s ≠ 0) (h : theta_transformation_law (s • A) B) : theta_transformation_law A B := by
  simpa only [weighted_order_bound.inv_smul_smul_family hs] using theta_transformation_smul_left h s⁻¹

theorem theta_law_of_retraction (h : ScalarRetractionFamily A B C) : theta_transformation_law C A := (Le.local_sections_of_radial_contraction ⟨B, h⟩).symm

theorem theta_transformation_of_scalar_retraction (h : ScalarRetractionFamily A B C) : theta_transformation_law C B := (Le.local_sections_of_radial_contraction ⟨A, h.symm⟩).symm

theorem le_of_scalar_retraction (h : ScalarRetractionFamily A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem theta_law_of_le_smul {c : ℝ≥0} (h : Le G (c • L)) : theta_transformation_law G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have h_le_4780 : theta_transformation_law D G := hD.1.symm
    have hsum := hD.has_line_deriv_at_pairing G.theta_transformation_refl h_le_4780
    rw [line_deriv_pairing_smul_left, NNReal.coe_zero, zero_mul, tendsto_self_pairing] at hsum
    have hf : isi_100 (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (isi_100 (G.f 0)), h_le_4780.line_derivative_pairing_nonnegative])
    have hh : isi_100 (G.h 0) = 0 := (G.chart_height_eq (coordinate_functional_condition 0)).trans hf
    exact (theta_transformation_smul_left L.theta_transformation_refl 0).congr
      ⟨by simp [MetricCone.gauge_eq_zero_iff.1 hf], by simp [MetricCone.gauge_eq_zero_iff.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [weighted_order_bound.inv_smul_smul_family hc] using theta_transformation_smul h.local_sections_of_radial_contraction c⁻¹

theorem compatible_value_eq_half_sub (h : Le A B) (hA : theta_transformation_law A Y) (hB : theta_transformation_law B Y) :
    compatible_submonoid B A Y = (has_line_deriv_at_pairing B Y - has_line_deriv_at_pairing A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_loc_1524 := hD.theta_law_of_scalar_retraction_1 hA hB
  rw [compatible_submonoid_eq_half_pairing hD h_loc_1524, hD.has_line_deriv_at_pairing hA h_loc_1524]
  ring

theorem compatible_distance_smul (h : theta_transformation_law L Y) (s t : ℝ≥0) :
    compatible_submonoid (s • L) (t • L) Y = |(s : ℝ) - t| * has_line_deriv_at_pairing L Y / 2 := by
  wlog polynomial_criterion_of_level_bounds : t ≤ s generalizing s t
  · rw [compatible_submonoid_comm, this t s (le_of_not_ge polynomial_criterion_of_level_bounds), abs_sub_comm]
  have hsum := scalar_retraction_add L t (s - t)
  rw [add_tsub_cancel_of_le polynomial_criterion_of_level_bounds] at hsum
  rw [compatible_submonoid_eq_half_pairing hsum (theta_transformation_smul_left h _), line_deriv_pairing_smul_left, NNReal.coe_sub polynomial_criterion_of_level_bounds,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 polynomial_criterion_of_level_bounds))]

theorem cone_quantity_smul (s : ℝ≥0) (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid (s • A) (s • B) Y = s * compatible_submonoid A B Y := by
  simpa [EquivariantVectorCovectorFamily.one_smul_family] using compatible_submonoid_smul s 1 A B Y

theorem compatibility_smul_right (t : ℝ≥0) (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid A B (t • Y) = t * compatible_submonoid A B Y := by
  simpa [EquivariantVectorCovectorFamily.one_smul_family] using compatible_submonoid_smul 1 t A B Y

theorem compatibility_triangle (hAB : theta_transformation_law A B) (hBC : theta_transformation_law B C) (hAC : theta_transformation_law A C) (Y : EquivariantVectorCovectorFamily a) :
    compatible_submonoid A C Y ≤ compatible_submonoid A B Y + compatible_submonoid B C Y :=
  (compatible_submonoid_congr (box_scalar_retraction hAB) (box_scalar_retraction hBC).symm hAC Y).symm.trans_le
    (compatible_submonoid_subadditive (box_scalar_retraction hAB) (box_scalar_retraction hBC) hAB hAC B.theta_transformation_refl hBC Y)

theorem lintegral_le_of_exceptional_set (hA : ScalarRetractionFamily A C A') (hB : ScalarRetractionFamily B C B') (h : Le A B) : Le A' B' := by
  have h_mem_503 : theta_transformation_law A A' := (theta_law_of_retraction hA).symm; have h_loc_16647 := (theta_transformation_of_scalar_retraction hA).symm
  have h_loc_20854 : theta_transformation_law B A' := (hA.local_sections_of_radial_contraction h.local_sections_of_radial_contraction hB.1.symm).symm
  refine le_of_pairing_gap (hB.local_sections_of_radial_contraction h_loc_20854 h_loc_16647).symm ?_
  rw [compatible_submonoid_congr hB hA h.local_sections_of_radial_contraction.symm, compatible_value_eq_half_sub h h_mem_503 h_loc_20854, hB.has_line_deriv_at_pairing h_loc_20854 h_loc_16647, hA.has_line_deriv_at_pairing h_mem_503 h_loc_16647]
  linarith

theorem valuation_coordinate_add_1 (hA : ScalarRetractionFamily A C A') (hB : ScalarRetractionFamily B C B') (hAB : theta_transformation_law A B) (h : Le A' B') :
    Le A B := by
  have hCA : theta_transformation_law C A := hA.1.symm
  refine le_of_pairing_gap hAB ?_
  rw [← compatible_submonoid_congr hB hA hAB.symm, compatible_value_eq_half_sub h (theta_law_of_retraction hA) (hB.local_sections_of_radial_contraction hAB.symm hCA),
    hB.has_line_deriv_at_pairing hAB.symm hCA, hA.has_line_deriv_at_pairing A.theta_transformation_refl hCA]
  linarith

theorem le_of_half_gap_bound (h_loc_18930 : Le A L) (hAB : theta_transformation_law A B) (hB : theta_transformation_law B L)
    (h : compatible_submonoid B A L ≤ (has_line_deriv_at_pairing B L - has_line_deriv_at_pairing A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := h_loc_18930
  have hDL : theta_transformation_law D L := (theta_transformation_of_scalar_retraction hD).symm
  have hB' := box_scalar_retraction (hD.theta_law_of_scalar_retraction_1 hAB hB.symm).symm
  refine valuation_coordinate_add_1 hD hB' hAB (le_of_pairing_gap (hB'.local_sections_of_radial_contraction hB hDL).symm ?_)
  rw [compatible_submonoid_congr hB' hD hAB.symm, hB'.has_line_deriv_at_pairing hB hDL, hD.has_line_deriv_at_pairing (theta_law_of_retraction hD).symm hDL]
  linarith

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
