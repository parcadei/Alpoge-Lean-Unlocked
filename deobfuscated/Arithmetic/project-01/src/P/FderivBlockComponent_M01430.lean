import P.ExistsUniformAdjointResidualBound_M47487

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ProjectiveVarieties_1.centralizes_rational_vector.coordinate_field
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)
theorem cont_diff_linear_operator : ContDiff ℝ ∞ (dist_le_of_approximates_linear : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L dist_le_of_approximates_linear X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp cont_diff_linear_operator)
theorem cont_diff_translated_coordinate : ContDiff ℝ ∞ G.translated_coordinate_estimate := ContDiff.sum fun _ _ => term G _ _
theorem cont_diff_section_operator : ContDiff ℝ ∞ G.section_operator := (ContDiff.sum fun _ _ => term G _ _).neg
theorem cont_diff_adjoint_residual : ContDiff ℝ ∞ G.exists_uniform_adjoint_residual_bound :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem fderiv_block_component {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem exists_translate_same_section_operator {X Y : E n →L[ℝ] E n} (h : dist_le_of_approximates_linear X = dist_le_of_approximates_linear Y) : G.translated_coordinate_estimate X = G.translated_coordinate_estimate Y ∧ G.section_operator X = G.section_operator Y := by
  unfold ExteriorOperatorData.translated_coordinate_estimate ExteriorOperatorData.section_operator
  rw [h]
  exact ⟨rfl, rfl⟩
theorem local_submodule_congr_eventually_eq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.extend_finsupp_equiv f y = G.extend_finsupp_equiv f' y := by
  unfold ExteriorOperatorData.extend_finsupp_equiv exists_simple_lie_algebra_realization
  rw [h.fderiv_eq]
end ProjectiveVarieties_1.centralizes_rational_vector.coordinate_field
