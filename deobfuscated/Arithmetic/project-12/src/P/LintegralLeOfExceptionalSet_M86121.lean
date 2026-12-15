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
  simpa only [inv_smul_smul_family hs] using theta_transformation_smul_left h s⁻¹

theorem theta_law_of_retraction (h : ScalarRetractionFamily A B C) : theta_transformation_law C A := h.local_sections_of_radial_contraction A.theta_transformation_refl h.1.symm

theorem theta_transformation_of_scalar_retraction (h : ScalarRetractionFamily A B C) : theta_transformation_law C B := h.local_sections_of_radial_contraction h.1 B.theta_transformation_refl

theorem le_of_scalar_retraction (h : ScalarRetractionFamily A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem theta_law_of_le_smul {c : ℝ≥0} (h : Le G (c • L)) : theta_transformation_law G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : has_line_deriv_at_pairing G G ≤ 0 := by
      simpa [line_deriv_pairing_smul_left] using h.pairing_le_of_theta_law G.theta_transformation_refl h.local_sections_of_radial_contraction.symm
    have h₂ : isi_100 (G.f 0) = 0 := by
      rw [tendsto_self_pairing] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : isi_100 (G.h 0) = 0 := by rw [G.chart_height_eq (coordinate_functional_condition 0), h₂]
    refine (L.theta_transformation_refl.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [gauge_eq_zero_iff.1 h₂]; simp
    · rw [gauge_eq_zero_iff.1 h₃]; simp
  · exact (theta_transformation_of_smul hc h.local_sections_of_radial_contraction.symm).symm

theorem compatible_value_eq_half_sub (h : Le A B) (hA : theta_transformation_law A Y) (hB : theta_transformation_law B Y) : compatible_submonoid B A Y = (has_line_deriv_at_pairing B Y - has_line_deriv_at_pairing A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_loc_1524 : theta_transformation_law D Y := hD.theta_law_of_scalar_retraction_1 hA hB
  rw [compatible_submonoid_eq_half_pairing hD h_loc_1524, hD.has_line_deriv_at_pairing hA h_loc_1524]
  ring

theorem compatible_distance_smul (h : theta_transformation_law L Y) (s t : ℝ≥0) : compatible_submonoid (s • L) (t • L) Y = |(s : ℝ) - t| * has_line_deriv_at_pairing L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [compatible_submonoid_comm, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [compatible_value_eq_half_sub (le_smul L hst) (theta_transformation_smul_left h t) (theta_transformation_smul_left h s), line_deriv_pairing_smul_left, line_deriv_pairing_smul_left,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem cone_quantity_smul (s : ℝ≥0) (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid (s • A) (s • B) Y = s * compatible_submonoid A B Y := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family, NNReal.coe_one, mul_one] using compatible_submonoid_smul s 1 A B Y

theorem compatibility_smul_right (t : ℝ≥0) (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid A B (t • Y) = t * compatible_submonoid A B Y := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family, NNReal.coe_one, one_mul] using compatible_submonoid_smul 1 t A B Y

theorem compatibility_triangle (hAB : theta_transformation_law A B) (hBC : theta_transformation_law B C) (hAC : theta_transformation_law A C) (Y : EquivariantVectorCovectorFamily a) :
    compatible_submonoid A C Y ≤ compatible_submonoid A B Y + compatible_submonoid B C Y := by
  rw [← compatible_submonoid_congr (box_scalar_retraction hAB) (box_scalar_retraction hBC.symm) hAC]
  exact compatible_submonoid_subadditive (box_scalar_retraction hAB) (box_scalar_retraction hBC.symm).symm hAB hAC B.theta_transformation_refl hBC Y

theorem lintegral_le_of_exceptional_set (hA : ScalarRetractionFamily A C A') (hB : ScalarRetractionFamily B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.local_sections_of_radial_contraction
  have hA' : theta_transformation_law A A' := (theta_law_of_retraction hA).symm
  have hB' : theta_transformation_law B A' := (hA.local_sections_of_radial_contraction hAB hB.1.symm).symm
  have hC' : theta_transformation_law C A' := (theta_transformation_of_scalar_retraction hA).symm
  refine le_of_pairing_gap (hB.local_sections_of_radial_contraction hB' hC').symm ?_
  rw [compatible_submonoid_congr hB hA hAB.symm, compatible_value_eq_half_sub h hA' hB', hB.has_line_deriv_at_pairing hB' hC', hA.has_line_deriv_at_pairing hA' hC']
  linarith

theorem valuation_coordinate_add_1 (hA : ScalarRetractionFamily A C A') (hB : ScalarRetractionFamily B C B') (hAB : theta_transformation_law A B) (h : Le A' B') : Le A B := by
  have hC : theta_transformation_law C A := hA.1.symm
  refine le_of_pairing_gap hAB ?_
  rw [← compatible_submonoid_congr hB hA hAB.symm, compatible_value_eq_half_sub h (theta_law_of_retraction hA) (hB.local_sections_of_radial_contraction hAB.symm hC), hB.has_line_deriv_at_pairing hAB.symm hC,
    hA.has_line_deriv_at_pairing A.theta_transformation_refl hC]
  linarith

theorem le_of_half_gap_bound (h_loc_18930 : Le A L) (hAB : theta_transformation_law A B) (hB : theta_transformation_law B L)
    (h : compatible_submonoid B A L ≤ (has_line_deriv_at_pairing B L - has_line_deriv_at_pairing A L) / 2) : Le A B := by
  have hA := h_loc_18930.local_sections_of_radial_contraction
  obtain ⟨D, hD⟩ := h_loc_18930
  have hBD : theta_transformation_law B D := (hD.theta_law_of_scalar_retraction_1 hAB hB.symm).symm
  have hDL : theta_transformation_law D L := (theta_transformation_of_scalar_retraction hD).symm
  refine valuation_coordinate_add_1 hD (box_scalar_retraction hBD) hAB (le_of_pairing_gap ((box_scalar_retraction hBD).local_sections_of_radial_contraction hB hDL).symm ?_)
  rw [compatible_submonoid_congr (box_scalar_retraction hBD) hD hAB.symm, (box_scalar_retraction hBD).has_line_deriv_at_pairing hB hDL]
  linarith [hD.has_line_deriv_at_pairing hA hDL]

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
