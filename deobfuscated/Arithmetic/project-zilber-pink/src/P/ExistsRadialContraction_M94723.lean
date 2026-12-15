module
public import P.EventuallyFinsetCondition_M19496
public import P.ExistsThresholdForLogBound_M24021
public import P.BasisCardPos_M52681
public import P.ReductionFiltrationLe_M48255
public import P.EventuallyExtensionBound_M62568
public import P.EventuallyModelLogBound_M00341
public import P.CardBasisEqFinrank_M72526
public import P.PairingSingletonEqIntegral_M08187
public import P.EventuallyLogCondition_M92904

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_radial_contraction (c₀ : ℝ) : ∃ (extension_set_of_finset : ℝ) (m0 : ℕ), c₀ ≤ extension_set_of_finset ∧ EquivariantRadialContraction h extension_set_of_finset m0 := by
  obtain ⟨c1, h1⟩ := h.eventually_number_field_condition
  obtain ⟨c2, h2⟩ := h.exists_threshold_for_log_bound
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := h.exists_log_threshold_1
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := h.eventually_extension_bound
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h5⟩ := h.eventually_model_log_bound
  obtain ⟨valuation_extension_of_approximation, abv_100⟩ := h.eventually_finset_condition
  obtain ⟨polynomial_reduction_of_finite_count, h7⟩ := h.exists_log_threshold_2
  obtain ⟨polynomial_criterion_of_valuation_bounds, h_loc_9582⟩ := h.eventually_log_condition_1
  obtain ⟨polynomial_elimination_of_local_criteria, h_loc_102⟩ := h.eventually_log_condition
  obtain ⟨rational_representation_exists, hlo_156⟩ := h.eventually_ideal_norm_bound
  obtain ⟨polynomial_degree_hypothesis_holds, h_loc_5274⟩ := h.eventually_field_bound
  obtain ⟨m0, hle_128, hm0, h12⟩ := h.exists_uniform_norm_threshold
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg curve_point_vanishing_of_fiber_hypotheses) (abs_nonneg integer_ring_criterion_of_saturation))
  have hb := And.intro (And.intro (abs_nonneg curve_point_bound_of_auxiliary_bounds) (abs_nonneg valuation_extension_of_approximation)) (And.intro (abs_nonneg polynomial_reduction_of_finite_count) (abs_nonneg polynomial_criterion_of_valuation_bounds))
  have hc := And.intro (And.intro (abs_nonneg polynomial_elimination_of_local_criteria) (abs_nonneg rational_representation_exists)) (And.intro (abs_nonneg polynomial_degree_hypothesis_holds) (abs_nonneg hle_128))
  obtain ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul⟩ := ha
  obtain ⟨⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩, a7, iterate_ack_six_le_ack_eight⟩ := hb
  obtain ⟨⟨hierarchy_le_of_domain_vector, h_le_4510⟩, h_loc_24500, h_le_229⟩ := hc
  set extension_set_of_finset : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |curve_point_vanishing_of_fiber_hypotheses| + |integer_ring_criterion_of_saturation| + |curve_point_bound_of_auxiliary_bounds| + |valuation_extension_of_approximation| + |polynomial_reduction_of_finite_count| + |polynomial_criterion_of_valuation_bounds| + |polynomial_elimination_of_local_criteria| +
    |rational_representation_exists| + |polynomial_degree_hypothesis_holds| + |hle_128|) with extension_size_le
  refine ⟨extension_set_of_finset, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      finite_conjugates_of_integral_tuple := by linarith
      initial_index_pos_1 := hm0
      initial_mass_le_extension := by linarith
      differential_height_data_of_coordinates_2 := h1 extension_set_of_finset (by linarith [le_abs_self c1])
      box := h2 extension_set_of_finset (by linarith [le_abs_self c2])
      ideal_multiplicity_le := h3 extension_set_of_finset (by linarith [le_abs_self curve_point_vanishing_of_fiber_hypotheses])
      theta_subobject := h4 extension_set_of_finset (by linarith [le_abs_self integer_ring_criterion_of_saturation])
      finite_log_condition_3 := h5  extension_set_of_finset (by linarith [le_abs_self curve_point_bound_of_auxiliary_bounds])
      node := abv_100 extension_set_of_finset (by linarith [le_abs_self valuation_extension_of_approximation])
      extension_set_bound := h7 extension_set_of_finset (by linarith [le_abs_self polynomial_reduction_of_finite_count])
      finset_log_condition := h_loc_9582 extension_set_of_finset (by linarith [le_abs_self polynomial_criterion_of_valuation_bounds])
      goodReduction := h_loc_102 extension_set_of_finset (by linarith [le_abs_self polynomial_elimination_of_local_criteria])
      cover := hlo_156 extension_set_of_finset (by linarith [le_abs_self rational_representation_exists])
      house := h_loc_5274 extension_set_of_finset (by linarith [le_abs_self polynomial_degree_hypothesis_holds])
      short := h12 extension_set_of_finset (by linarith [le_abs_self hle_128]) }

end MaskedCoefficientBounds

end com_125.Field
