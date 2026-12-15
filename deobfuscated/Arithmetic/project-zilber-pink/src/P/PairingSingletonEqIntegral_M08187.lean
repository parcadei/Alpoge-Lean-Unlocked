module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsThresholdForLogBound_M24021
public import P.ExistsFiniteCongruenceRepresentatives_M49982
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.ExistsSupportedHeightApproximation_M68618
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.ExistsUniformWeightPowerBound_M00188
import P.PrimeWeightBoundOfUniformEstimate_M26905
import P.IntegralBoundLeOne_M09622
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace GaloisConjugates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_singleton_eq_integral (h : Ext L) : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass

theorem log_place_weight_nonneg (h : Ext L) (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def local_divisor_spaces (h : MaskedCoefficientBounds L) : h.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun p => (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero⟩

theorem local_divisor_weight_eq_height (h : MaskedCoefficientBounds L) (y : h.W.M.F) : h.local_divisor_weight (local_divisor_spaces h) y = h.height_1 y := by
  simp [MaskedCoefficientBounds.local_divisor_weight, local_divisor_spaces]

theorem abs_pairing_sub_le_dist_mul_dist (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) (y y' : h.W.M.F) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X)
    (hn : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0) :
    |(h.exists_alg_closed_valuation_extension p).b y n - (h.exists_alg_closed_valuation_extension p).b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have key := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero
  simp only [(h.exists_alg_closed_valuation_extension p).base_value_eq_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral h.toExt) y y') dist_nonneg)

theorem local_weight_perturbation (h : MaskedCoefficientBounds L) (ν : h.LocalDivisorSpaces) (y y' : h.W.M.F) (K : ℝ) (hK : h.height_1 y' ≤ h.height_1 y + K) :
    h.local_divisor_weight ν y' ≤ h.local_divisor_weight ν y + K + dist y' y * h.local_divisor_measure ν := by
  unfold MaskedCoefficientBounds.local_divisor_weight MaskedCoefficientBounds.local_divisor_measure
  have key : ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := abs_pairing_sub_le_dist_mul_dist h p y y' (ν.n p) (ν.compact_chart_density_gluing p)
    rw [dist_comm y y'] at hb
    have hw := log_place_weight_nonneg h.toExt p
    calc h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p) - h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y' (ν.n p)
        = h.log_place_weight p * ((h.exists_alg_closed_valuation_extension p).b y (ν.n p) - (h.exists_alg_closed_valuation_extension p).b y' (ν.n p)) := by ring
      _ ≤ h.log_place_weight p * (dist y' y * dist (ν.n p) ProjectiveKobayashiChain.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by ring
  linarith

theorem supported_on_variables_mono {h : Ext L} {K K' : Finset prime_measure_index} {x : h.W.M.F} (hK : K ⊆ K') (hx : supported_on_variables K x) :
    supported_on_variables K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem supported_variables_preserved {h : Ext L} {K : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables K x) : supported_on_variables K x.exists_maximal_ideal_of_valuation := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  simp only [Mri_100.exists_maximal_ideal_of_valuation, NormalizedMeasureAction.permutation_scalar_action, NormalizedMeasureAction.projection_coloring_invariant, e]

theorem supported_on_union {h : Ext L} {K K' : Finset prime_measure_index} {x x' : h.W.M.F} (hx : supported_on_variables K x) (hx' : supported_on_variables K' x') :
    supported_on_variables (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := supported_on_variables_mono Finset.subset_union_left hx g I' hg hd
  have e' := supported_on_variables_mono Finset.subset_union_right hx' g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e e' ⊢
  rw [NormalizedMeasureAction.action_map_add, e, e']

theorem projection_norm_le (h : Ext L) (y : h.W.M.F) : isi_100 (exi_148 y) ≤ isi_100 y := by
  obtain ⟨hN, h_loc_19086, -⟩ := h.polar_projection_spec y
  have hip := (h.mem_polar_cone_iff_pairing_eq_zero (h.exists_nonzero_twisted_power_sum y)).1 hN _ (h.kernel_projector_properties y y 0 1).1
  have hsq := norm_add_sq_1 (h.exists_nonzero_twisted_power_sum y) (exi_148 y)
  rw [← h_loc_19086, hip] at hsq
  nlinarith [matrix_norm_nonneg (exi_148 y), matrix_norm_nonneg y, sq_nonneg (isi_100 (h.exists_nonzero_twisted_power_sum y))]

theorem projector_norm_le_add_dist (h : Ext L) (u u' : h.W.M.F) : isi_100 (exi_148 u) ≤ isi_100 (exi_148 u') + dist u u' :=
  ModularMeasures.projector_value_le_add_dist u u'

end GaloisConjugates

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_log_threshold_2 : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.field_measure_condition extension_set_of_finset := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_prime_sum_bound
  obtain ⟨coordinate_transform, h_loc_13642⟩ := h.exists_threshold_for_log_bound
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set MeasureContinuity_1 : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with h_arg_9800
  have hlo_152 : 8 ≤ MeasureContinuity_1 := by nlinarith
  set exi_122 := max coordinate_transform 0 with h_arg_8790
  have analytic_polynomial_condition_of_special_linear : 0 ≤ exi_122 := le_max_right _ _
  have hB0 : h.measure_bound_condition exi_122 := h_loc_13642 exi_122 (le_max_left _ _)
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (MeasureContinuity_1 + 1)) / Real.log 2 with h_arg_5284
  have h_loc_4558 : 0 ≤ Real.log (8 * (MeasureContinuity_1 + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := exi_122 * (MeasureContinuity_1 + 1) * M + |c0| / Real.log 2 with h_loc_10744
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * MeasureContinuity_1 + 3 + K, fun extension_set_of_finset extension_size_le => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value MeasureContinuity_1 exi_122 M K
  have hm := GaloisConjugates.pairing_singleton_eq_integral h.toExt
  have hlo_118 : 0 ≤ R := by linarith
  set exists_theta_ne_zero := isi_100 (exi_148 y) with h_arg_11789
  have h_le_4736 : 0 ≤ exists_theta_ne_zero := matrix_norm_nonneg _
  have h_ne_zero_1249 : exists_theta_ne_zero ≤ R :=
    (GaloisConjugates.projection_norm_le h.toExt y).trans (AverageEstimates.height_le_of_filtration hm hlo_118 hy.range)
  obtain ⟨φ, J, h_loc_4991, h_measurable_34, h_loc_4491, h_loc_16021, h_mem_219, hN, h_ne_zero_238⟩ := hc0 y I₀ hy.mean
  rw [← h_arg_11789] at h_mem_219 h_ne_zero_238
  set ε := δ / 8 with h_arg_3884
  have hε : 0 < ε := by positivity
  set maximal_valuation_difference := MeasureContinuity_1 * R + 2 * ε with h_arg_7509
  obtain ⟨yr, h_arg_10852, h_arg_499, h_arg_4852, h_arg_10389, h_arg_7743⟩ :=
    GaloisSubobject.exists_supported_height_approximation h.toExt (R' := maximal_valuation_difference) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨mem_range_iff_exists_quotient, h_arg_9489, h_arg_11069, h_arg_1648, h_arg_4779, h_arg_2874⟩ :=
    GaloisSubobject.exists_supported_height_approximation h.toExt (R' := maximal_valuation_difference) hε h_loc_4991 h_mem_219 (by nlinarith) h_loc_4491
  have h_le_6915 : ε ≤ maximal_valuation_difference := by nlinarith
  clear_value exists_theta_ne_zero ε maximal_valuation_difference
  have height_bound_scaled_monomial := hB0 yr mem_range_iff_exists_quotient ε maximal_valuation_difference hε h_le_6915 h_arg_10852 h_arg_9489 h_arg_499 h_arg_11069 (GaloisConjugates.local_divisor_spaces h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, GaloisConjugates.local_divisor_weight_eq_height] at height_bound_scaled_monomial
  set z := yr ⊞₂ mem_range_iff_exists_quotient with h_arg_1171
  have h_loc_4881 : h.type_a_weight_parity_condition z := h.estimate_add_pairing_le h_arg_10852 h_arg_9489
  have h_mem_1236 : filtration_level_condition z (2 * maximal_valuation_difference) := filtration_level_condition.filtration_sum_level_bound ⟨h_arg_499.2.1, h_arg_499.2.2⟩ ⟨h_arg_11069.2.1, h_arg_11069.2.2⟩
  have h_loc_12911 : |yr.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * ε := by
    have e := Mri_100.abs_sub_le_dist_of_normalized hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have h_loc_2478 : |mem_range_iff_exists_quotient.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * ε := by
    have e := Mri_100.abs_sub_le_dist_of_normalized hm mem_range_iff_exists_quotient φ
    rw [h_measurable_34, sub_zero] at e
    linarith
  have h_le_1494 : |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * ε := by
    rw [h_arg_1171, Mri_100.filtration_sum_projection]
    have := abs_add_le yr.mul_volume_ball_le_lintegral_of_circle_average mem_range_iff_exists_quotient.mul_volume_ball_le_lintegral_of_circle_average
    linarith
  have hr := Ext.IsRat.exists_maximal_ideal_of_valuation (h := h.toExt) h_loc_4881 h_mem_1236
  set x := y ⊞₂ φ with h_arg_1444
  have hxm : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_arg_1444, Mri_100.filtration_sum_projection, hy.mean, h_measurable_34, add_zero]
  have h_lt_573 : dist z x ≤ 4 * ε := by
    have := dist_translate_scaled_sum yr mem_range_iff_exists_quotient y φ
    linarith
  have h_mem_548 : dist z.exists_maximal_ideal_of_valuation x ≤ 4 * ε := ((PrimeLocalAnalysis.dist_normalize_le_of_zero hm z hxm).1).trans h_lt_573
  have h_loc_12324 : isi_100 φ ≤ MeasureContinuity_1 * exists_theta_ne_zero := AverageEstimates.height_le_of_filtration hm (by positivity) h_mem_219
  have h_loc_11044 : dist x y = isi_100 φ := by rw [dist_comm]; exact dist_add_right_1 y φ
  have hdist : dist z.exists_maximal_ideal_of_valuation y ≤ MeasureContinuity_1 * exists_theta_ne_zero + 4 * ε := by
    have := dist_triangle z.exists_maximal_ideal_of_valuation x y
    linarith
  have h_loc_21534 : exi_148 x = 0 := (PrimeLocalAnalysis.mem_polar_cone_iff_pairing_eq_zero x).1 hN
  have hne_102 : isi_100 (exi_148 z.exists_maximal_ideal_of_valuation) ≤ 4 * ε := by
    have := GaloisConjugates.projector_norm_le_add_dist h.toExt z.exists_maximal_ideal_of_valuation x
    rw [h_loc_21534, prime_local_map_zero] at this
    linarith
  set Λ := Real.log (2 * R / δ) with h_arg_9361
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have h_le_3902 : 0 ≤ Λ := h_loc_5194.le.trans hΛ
  clear_value Λ
  have h_loc_15680 : 2 * ε ≤ R := by rw [h_arg_3884]; linarith
  have h_le_8788 : maximal_valuation_difference ≤ (MeasureContinuity_1 + 1) * R := by rw [h_arg_7509]; linarith
  have h_lt_636 : 0 < maximal_valuation_difference := hε.trans_le h_le_6915
  have coefficient_norm_4 : Real.log (2 * maximal_valuation_difference / ε) ≤ Real.log (8 * (MeasureContinuity_1 + 1)) + Λ := by
    rw [h_arg_9361, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * maximal_valuation_difference / ε = 16 * maximal_valuation_difference / δ := by rw [h_arg_3884]; field_simp; ring
      _ ≤ 16 * ((MeasureContinuity_1 + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (MeasureContinuity_1 + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (MeasureContinuity_1 + 1)) ≤ Real.log (8 * (MeasureContinuity_1 + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_loc_5194]
    exact mul_le_mul_of_nonneg_left hΛ h_loc_4558
  have hL : Real.log (2 * maximal_valuation_difference / ε) ≤ M * Λ := by
    calc Real.log (2 * maximal_valuation_difference / ε) ≤ Real.log (8 * (MeasureContinuity_1 + 1)) + Λ := coefficient_norm_4
      _ ≤ Real.log (8 * (MeasureContinuity_1 + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [h_arg_5284]; ring
  have h_lt_325 : 0 ≤ Real.log (2 * maximal_valuation_difference / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_le_7417 : 0 ≤ MeasureContinuity_1 + 1 := by linarith only [hlo_152]
  have h_le_536 : exi_122 * maximal_valuation_difference * Real.log (2 * maximal_valuation_difference / ε) ≤ exi_122 * (MeasureContinuity_1 + 1) * M * (R * Λ) := by
    calc exi_122 * maximal_valuation_difference * Real.log (2 * maximal_valuation_difference / ε) ≤ exi_122 * ((MeasureContinuity_1 + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_le_8788 analytic_polynomial_condition_of_special_linear) hL h_lt_325 (mul_nonneg analytic_polynomial_condition_of_special_linear (mul_nonneg h_le_7417 hlo_118))
      _ = exi_122 * (MeasureContinuity_1 + 1) * M * (R * Λ) := by ring
  have h_le_1009 : h.height_1 mem_range_iff_exists_quotient ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * exists_theta_ne_zero ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_4736).trans (mul_le_mul_of_nonneg_left h_ne_zero_1249 (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_loc_5194]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) hlo_118)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, h_arg_4779, h_ne_zero_238]
  have h_le_5348 : 0 ≤ R * Λ := mul_nonneg hlo_118 h_le_3902
  have h_le_3243 : K ≤ extension_set_of_finset := by linarith only [extension_size_le, hlo_152, hK]
  have h_le_486 : h.height_1 z ≤ h.height_1 y + extension_set_of_finset * R * Λ := by
    have e2 : K * (R * Λ) ≤ extension_set_of_finset * (R * Λ) := mul_le_mul_of_nonneg_right h_le_3243 h_le_5348
    have spe_100 : K * (R * Λ) = exi_122 * (MeasureContinuity_1 + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [h_loc_10744]; ring
    have : extension_set_of_finset * R * Λ = extension_set_of_finset * (R * Λ) := by ring
    rw [this]
    linarith only [e2, spe_100, height_bound_scaled_monomial, h_arg_10389, h_le_1009, h_le_536]
  have h_loc_19600 : h.height_1 z.exists_maximal_ideal_of_valuation ≤ h.height_1 y + extension_set_of_finset * R * Λ := hr.ht.trans h_le_486
  have hcR : (2 * MeasureContinuity_1 + 3) * R ≤ extension_set_of_finset * R := mul_le_mul_of_nonneg_right (by linarith only [extension_size_le, hK]) hlo_118
  have h_loc_17786 : MeasureContinuity_1 * exists_theta_ne_zero ≤ extension_set_of_finset * exists_theta_ne_zero := mul_le_mul_of_nonneg_right (by linarith only [extension_size_le, hK, hlo_152]) h_le_4736
  have h_loc_5674 : 8 * ε = δ := by rw [h_arg_3884]; ring
  refine ⟨z.exists_maximal_ideal_of_valuation, J, h_loc_16021, GaloisConjugates.supported_variables_preserved (GaloisConjugates.supported_on_union h_arg_4852 h_arg_1648), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * maximal_valuation_difference = 2 * (MeasureContinuity_1 * R) + 4 * ε := by rw [h_arg_7509]; ring
      linarith only [e, h_le_1494, hcR, h_loc_5674, hδ1, hR]
    · linarith only [hy.ht, h_le_486]
  · linarith only [hdist, h_loc_17786, h_loc_5674, hε]
  · linarith only [hne_102, h_loc_5674, hε]
  · intro ν
    exact GaloisConjugates.local_weight_perturbation h ν y z.exists_maximal_ideal_of_valuation _ h_loc_19600

end MaskedCoefficientBounds


end com_125.Field
