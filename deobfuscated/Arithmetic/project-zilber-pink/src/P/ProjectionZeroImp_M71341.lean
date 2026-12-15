module
public import P.LocalDefectBound_M63302
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.BoundedParameterSetOfLoc_M68071
public import P.LocalSectionOfZeroProjection_M01210

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {Γ Δ : Type}

theorem masked_prime_estimate (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Indep Z Z')
    {a : configuration_space prime_measure_index} (ha : a.EventualResidueModel) (hu : bou_100 Z (h.W.F a)) {x : h.W.M.F} (hx : bou_100 Z' x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    local_derivation_defect (h.exists_alg_closed_valuation_extension p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h.W.eventual_residue_invariants ha).1
  haveI := h.is_dense_of_hypotheses
  have hip : matrix_family_bilinear_form (h.W.F a) x = 0 := bilinear_form_eq_zero_of_indep int_109 (mem_polar_cone_of_eventual_residue_model ha) hu hx
  have hnn := local_derivation_defect_nonneg (h.exists_alg_closed_valuation_extension p) hu0 hx0
  have hb := bounded_parameter_of_zero_component hI p int_109 ha hu hx hx0
  unfold local_derivation_defect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem projection_zero_imp (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Indep Z Z')
    {a : configuration_space prime_measure_index} (ha : a.EventualResidueModel) (hu : bou_100 Z (h.W.F a)) {x : h.W.M.F} (hx : bou_100 Z' x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    {y : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y (h.W.F a) ≤ (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x ⊞₂ h.W.F a)) := by
  have hd := masked_prime_estimate hI p int_109 ha hu hx hx0
  have h' := local_defect_bound (h.exists_alg_closed_valuation_extension p) hy hx0 (h.W.eventual_residue_invariants ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end com_125.Field.Quantitative_1
