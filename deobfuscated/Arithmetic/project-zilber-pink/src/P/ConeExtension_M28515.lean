module

public import P.MatrixFamilyPairingComm_M10674
public import P.PiLpDistSqEqSum_M44549

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MetricCone
theorem cone_extension {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [MetricCone X]
    [Had_100 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (wed_100 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ matrix_family_bilinear_form (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have h_loc_13934 : (0 : E) ∈ C := by simpa using hC 0 v wed_100
  have hn : ∀ u ∈ C, isi_100 (f u) = ‖u‖ := fun u hu => by
    rw [isi_100, ← h0, hf u hu 0 h_loc_13934, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, matrix_family_bilinear_form (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [matrix_family_bilinear_form, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v wed_100 w hw
  refine ⟨?_, hi v wed_100 w hw, fun a => ?_⟩
  · have hs : isi_100 (f v ⊞₂ f w) = isi_100 (f (v + w)) := by
      have hb := norm_add_sq_1 (f v) (f w)
      rw [hn v wed_100, hn w hw, hi v wed_100 w hw] at hb
      rw [hn _ hvw, ← sq_eq_sq₀ (matrix_norm_nonneg _) (norm_nonneg _), hb, norm_add_sq_real]; ring
    refine add_of_eventual_residue_model hs.ge (le_of_eq ?_)
    rw [hs, hn _ hvw, hi _ hvw v wed_100, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · have ha := hC a v wed_100
    have he := add_of_eventual_residue_model (w := f ((a : ℝ) • v)) (x := a • f v) (y := 0) ?_ ?_
    · rwa [box_zero_eq_top] at he
    · rw [box_zero_eq_top, hn _ ha, gauss_valuation_smul, hn v wed_100, norm_smul, NNReal.norm_eq]
    · rw [box_zero_eq_top, bilinear_form_zero_right, add_zero, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hi _ ha v wed_100, hn v wed_100,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
end MetricCone

end Ari_102
