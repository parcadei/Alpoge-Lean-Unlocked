import P.AdmissiblePairOfWeightNonpos_M74285
import P.ExistsBoundedAnnihilatorOfAeval_M42762

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace WeightedLatticeFiltration

theorem constant_radius_family_estimate {K : Type} [Field K] {W : NormalizedMeasureAction K} {u v : W.M.F} {d : ℝ}
    (h : isi_100 v ^ 2 - d * isi_100 v ≤ matrix_family_bilinear_form v u) : dist u v ^ 2 ≤ isi_100 u ^ 2 - isi_100 v ^ 2 + 2 * d * isi_100 v := by
  rw [matrix_family_bilinear_form, dist_comm] at h
  linarith

end WeightedLatticeFiltration

open WeightedLatticeFiltration in
theorem lifting_weight_le_relative_weight : WeightedLatticeFiltration := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo height_linear_forms_le hν E hE
  set a := isi_100 (L.G j E)
  set b := isi_100 (L'.G j E)
  have ha : a ^ 2 = j * det_scaled_evaluations_eq_smul η := (L.good j).norm_sq_eq_step_sum h hE
  have hb : b ^ 2 = j * det_scaled_evaluations_eq_smul η' := (L'.good j).norm_sq_eq_step_sum h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := dist_nonneg
  have harnack_imaginary_part : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := equivariant_filtration_integral_bound hy (PrimeIndexedMeasures.equivariant_filtration_smul_1 (L.good j).equivariant_filtration_assignment_of_approx l) height_linear_forms_le hE
  rw [gauss_valuation_smul] at hn
  have hp0 : isi_100 (exi_148 (y E)) ≤ ν := hν E hE
  have form_nonneg_of_mem : 0 ≤ isi_100 (y E) := dist_nonneg
  have hp1 : 0 ≤ isi_100 (exi_148 (y E)) := dist_nonneg
  have hip := equivariant_filtration_local_estimate (PrimeIndexedMeasures.equivariant_filtration_smul_1 (L'.good j).equivariant_filtration_assignment_of_approx l) (((L'.good j).indicator_transform_le_smul h').smul l) hE.1
    (f := id) hE (hy.exists_base_coordinates_of_galois_stable_line hE) (comparison_iff_forall_uniformizations.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ isi_100 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, gauss_valuation_smul] using constant_radius_family_estimate hip
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hE.1
  have has_matrix_derivative_at_ratio : 0 ≤ d := dist_nonneg.trans (hlo E' E (uniform_pair_iff.2 ⟨hle_121, hE, ind⟩))
  have hsq : isi_100 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem (by linarith) 2
  have shifted_commutator_sandwich_eq_zero : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have mul_106 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl has_matrix_derivative_at_ratio) (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end w_arith.E.PrimePowerResidues
