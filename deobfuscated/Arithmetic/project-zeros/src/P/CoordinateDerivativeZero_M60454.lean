module

public import P.MapPolynomialFamilyComp_M57794
public import P.ExistsBoundedIntEvalNeZero_M62502

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldVolume_2

open Ari_102 com_125 com_125.Field MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem coordinate_derivative_zero_1 {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) : det_linear_evaluations_eq_det_mul_det h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1 =
      weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold siegel_geometry_of_analytic_data
    congr 1
    funext p
    rw [Mri_100.zero_step]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : lift_subspace_1 h E (fun _ => (0 : h.W.M.F)) 1 =
      weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun m : Fin (antilinear_part_eq k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply int_102.Sub.ext
    intro x
    rw [lift_subspace_1, recursive_weight_bound, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_matrix_preimage_iff, matrix_action_comp_1, hV, weighted_atlas_transform.mem_coordinate_product_iff, weighted_atlas_transform.mem_coordinate_product_iff]
    constructor
    · intro hx m
      split_ifs with hm
      · exact int_102.Sub.subfield_condition_top _
      · rw [int_102.Sub.mem_bot_of_empty_variables]
        funext u
        refine NumberFieldPolynomial_4.coordinate_power_expansion E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, int_102.Sub.mem_bot_of_empty_variables] at h0
        have h_loc_23187 := congrFun h0 ()
        rw [binary_map_apply_eq_sum, Pi.zero_apply] at h_loc_23187
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) h_loc_23187
        split_ifs with h1
        · rw [NumberFieldPolynomial_4.first_row_entry_of_lt E v _ rfl m' h1]
        · rw [NumberFieldPolynomial_4.high_coordinate_vanishes E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [int_102.Sub.mem_bot_of_empty_variables]
        funext u
        rw [binary_map_apply_eq_sum]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [NumberFieldPolynomial_4.first_row_entry_of_lt E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, int_102.Sub.mem_bot_of_empty_variables] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact int_102.Sub.subfield_condition_top _
  have h_loc_11380 : h.W.GeneratedSublattice (⊤ : h.W.M.Sub Unit) := int_102.GeneratedSublattice.gen h.W.top_mem_place_system
  have h_le_6269 : h.W.GeneratedSublattice (⊥ : h.W.M.Sub Unit) := int_102.GeneratedSublattice.bot Unit
  unfold det_linear_evaluations_eq_det_mul_det
  rw [hG, hV, h.statistic_weighted_sum _ (fun m => by split_ifs; exacts [h_loc_11380, h_le_6269]),
    h.statistic_weighted_sum _ (fun p => by split_ifs; exacts [h_le_6269, h_loc_11380])]
  simp only [apply_ite h.finite_model_statistic, h.sublattice_weight_top, h.submodule_measure_bot, ite_self, Finset.sum_const_zero, sub_zero]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldVolume_2
