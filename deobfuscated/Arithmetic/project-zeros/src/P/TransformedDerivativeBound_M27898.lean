module
public import P.MapPolynomialFamilyComp_M57794
public import P.SubmoduleMapSmul_M52716
public import P.GeneratedSublatticeLift_M40719
public import P.TruncationBounded_M88700
public import P.RatioMultiplierAddBound_M94349
public import P.PermutationMatrixAction_M72056

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem transformed_derivative_bound (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.IntegralUnimodularLifts k), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.type_a_weight_parity_condition (z v)) → (∀ v, ∃ R : ℕ, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) → ∀ b : ℕ, 1 ≤ b →
      det_linear_evaluations_eq_det_mul_det h E (transform_model_tuple h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (Fin_101.eta_100 ((z v).step (a : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        det_linear_evaluations_eq_det_mul_det h E (transform_model_tuple h z (2 * b)) (2 * b) := by
  obtain ⟨C, analytic_geometry, hC⟩ := coordinate_derivative_lower_bound h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E h_loc_6884 hoff z hf hint b hb
  have hfu : ∀ v, h.type_a_weight_parity_condition (transform_model_tuple h z b v) := fun v => GaloisResidues.weight_parity_of_scaling h (z v) (hf v) _
  have hfz : ∀ v, h.type_a_weight_parity_condition (transform_model_tuple h z (2 * b) v) := fun v => GaloisResidues.weight_parity_of_scaling h (z v) (hf v) _
  have hwu : h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h (transform_model_tuple h z b) (2 * b)) :=
    GaloisInvariants_1.saturated_weighted_sublattice h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h (transform_model_tuple h z (2 * b)) (2 * b)) :=
    GaloisInvariants_1.saturated_weighted_sublattice h.toExt _ fun p => (hfz p.1).2 _
  have exists_square_parameter_configuration := hC E h_loc_6884 hoff (2 * b) (by omega) (transform_model_tuple h z (2 * b)) (transform_model_tuple h z b) hwz hwu
  have hrange := coordinate_derivative_double h E hoff (transform_model_tuple h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact GaloisResidues.truncation_bounded h (z v) hR b) hfu
  have hlen := GaloisResidues.ratio_multiplier_add_bound h z b
  rw [hrange] at exists_square_parameter_configuration
  push_cast at exists_square_parameter_configuration
  have exh_100 : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [exh_100] at exists_square_parameter_configuration
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
