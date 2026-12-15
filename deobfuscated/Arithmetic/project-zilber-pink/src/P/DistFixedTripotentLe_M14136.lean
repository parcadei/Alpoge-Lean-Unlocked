module
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.Place_M18843
public import P.Bounded_M58991
public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.IntegralZeroSetBounds_M47483
public import P.OriginMemUnitCone_M44958
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.IntegrableStepSubIndicator_M80717
import P.ResidueWeightEqSucc_M71103
import P.DistNormalizeLeOfZero_M88122
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1.GaloisNumberField
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

section Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem chart_density_eq_zero (y : Mri_100 𝔏) : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent y) = 0 :=
  (v.filtration_projection_properties y y).2.1

theorem dist_fixed_tripotent_le (y y' : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent y') ≤ dist y y' :=
  (v.filtration_projection_properties y y').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y')

theorem bounded_fixed_point {y : Mri_100 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : filtration_level_condition y.exists_maximal_ideal_of_valuation φ) :
    v.T.Bounded_1 (v.exists_fixed_tripotent_of_idempotent y).pt.1 φ :=
  NonnegativeScaleBounds.bounded_on_fixed_point v hφ hy

theorem truncation_valuation_bound (hm : paired_integrals_eq_diagonal 𝔏 = 1) (y : Mri_100 𝔏) (a : ℝ≥0) : filtration_level_condition (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have height_linear_forms_le : (y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average ≤ a := by
    have hs : ∀ β, (y.prime_weight_bound_of_uniform_estimate a).step β ≤ (Mri_100.const (a : ℝ) : Mri_100 𝔏).step β := by
      intro β
      rw [Mri_100.truncated_filtration_step, Mri_100.const_step]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := Mri_100.value_mono_of_step_le hs
    rwa [Mri_100.average_const_1, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average := by
    have hs : ∀ β, (Mri_100.const (-(a : ℝ)) : Mri_100 𝔏).step β ≤ (y.prime_weight_bound_of_uniform_estimate a).step β := by
      intro β
      rw [Mri_100.truncated_filtration_step, Mri_100.const_step]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := Mri_100.value_mono_of_step_le hs
    rwa [Mri_100.average_const_1, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average ≤ -(a : ℝ) := by linarith
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_step, Mri_100.truncated_filtration_step, if_pos h1]
  · have h1 : ¬ β - -(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average ≤ (a : ℝ) := by push_neg; linarith
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_step, Mri_100.truncated_filtration_step, if_neg h1, if_neg h2]

theorem truncation_error_le {x : Mri_100 𝔏} (hx : filtration_integrability_condition x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ 4 * isi_100 x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.dist_sq_approx_le_pow (σ := isi_100 x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ (4 * isi_100 x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * isi_100 x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.prime_weight_bound_of_uniform_estimate a)]

theorem fixed_point_error_le {x : Mri_100 𝔏} (hx : filtration_integrability_condition x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toCommensurableSublatticeFamily.X, v.compact_chart_density_gluing n = 0 ∧ v.T.Bounded_1 n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.exists_fixed_tripotent_of_idempotent x) ≤ 4 * isi_100 x ^ 2 / a := by
  refine ⟨v.exists_fixed_tripotent_of_idempotent (x.prime_weight_bound_of_uniform_estimate a), chart_density_eq_zero v _, bounded_fixed_point v (by positivity) (truncation_valuation_bound v.pairing_singleton_eq_integral x a), ?_⟩
  calc dist (v.exists_fixed_tripotent_of_idempotent (x.prime_weight_bound_of_uniform_estimate a)) (v.exists_fixed_tripotent_of_idempotent x) ≤ dist (x.prime_weight_bound_of_uniform_estimate a) x := dist_fixed_tripotent_le v _ _
    _ = dist x (x.prime_weight_bound_of_uniform_estimate a) := dist_comm _ _
    _ ≤ 4 * isi_100 x ^ 2 / a := truncation_error_le hx ha

end Place_1

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem integrable_of_masked_bounds {x : h.W.M.F} (hx : satisfies_masked_bounds h x) : filtration_integrability_condition x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact integrable_of_eventual_residue_model (W := h.W) hy

theorem valuation_extension_dist_bound (p : PadicComplexValuation L) {x : h.W.M.F} (hx : satisfies_masked_bounds h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X, (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0 ∧ (h.exists_alg_closed_valuation_extension p).T.Bounded_1 n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) ≤ 4 * isi_100 x ^ 2 / a :=
  fixed_point_error_le (h.exists_alg_closed_valuation_extension p) (integrable_of_masked_bounds h hx) ha

end Host

end com_125.Field.Quantitative_1.GaloisNumberField
