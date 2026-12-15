module
public import P.MapPolynomialFamilyComp_M57794
public import P.RankTopUnitEqOne_M69776

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.GaloisResidues

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem ratio_multiplier_add_bound {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z (2 * b)) (2 * b)) -
        Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z (2 * b)) (2 * b) ⊓ siegel_geometry_of_analytic_data h (transform_model_tuple h z b) (2 * b))) +
      (Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z b) (2 * b)) -
        Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z (2 * b)) (2 * b) ⊓ siegel_geometry_of_analytic_data h (transform_model_tuple h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (Fin_101.eta_100 ((z v).step (a : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show siegel_geometry_of_analytic_data h (transform_model_tuple h z (2 * b)) (2 * b) ⊓ siegel_geometry_of_analytic_data h (transform_model_tuple h z b) (2 * b) =
      weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).prime_weight_bound_of_uniform_estimate ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).prime_weight_bound_of_uniform_estimate (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from weighted_atlas_transform.weighted_sum_inf _ _]
  simp only [siegel_geometry_of_analytic_data, transform_model_tuple, weighted_atlas_transform.rank_direct_sum_eq_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => double_step_weight_bound h (z v) b

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.GaloisResidues
