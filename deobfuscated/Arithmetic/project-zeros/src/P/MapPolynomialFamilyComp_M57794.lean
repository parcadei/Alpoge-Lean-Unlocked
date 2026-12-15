module
public import P.SubmoduleValueEqLimit_M62837
public import P.UnimodularLiftHouseBound_M20845

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) {k : ℕ}

def antilinear_part_eq (k b : ℕ) : ℕ := 2 * k * b

def exists_monic_annihilator_of_commute {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (v : Fin k) : (𝓞 L)[X] := weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v) 0

def lift_polynomial {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (v : Fin k) : (𝓞 L)[X] := weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v) 1

def exists_germ_action_hom {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) : (𝓞 L)[X] := ∏ v, exists_monic_annihilator_of_commute E v

def eval_bivariate (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def unimodular_lift_subspace {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def siegel_geometry_of_analytic_data (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def transcendence_under_algebraic_extension {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) (𝓞 L) :=
  fun p j => (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std p.1)⁻¹ 0 ^ (j : ℕ) * weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std p.1)⁻¹ 1 ^ (antilinear_part_eq k b - 1 - j)).coeff p.2

def exists_simple_lie_algebra_realization {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (exists_monic_annihilator_of_commute E p.1 ^ (p.2 : ℕ) * lift_polynomial E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, exists_monic_annihilator_of_commute E v' ^ (2 * b)).coeff r

def map_polynomial_family_comp {h : MaskedCoefficientBounds L} (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) (𝓞 L) :=
  fun r m => (exists_germ_action_hom E ^ ((antilinear_part_eq k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def recursive_weight_bound (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (antilinear_part_eq k b)) :=
  int_102.Sub.exi_108 (toF (transcendence_under_algebraic_extension E b)) (siegel_geometry_of_analytic_data h z b)

def lift_subspace_1 (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (antilinear_part_eq k b)) :=
  int_102.Sub.exi_108 (toF (map_polynomial_family_comp E b)) (recursive_weight_bound h E z b)

def det_linear_evaluations_eq_det_mul_det (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.finite_model_statistic (lift_subspace_1 h E z b) - h.finite_model_statistic (siegel_geometry_of_analytic_data h z b)

def transform_model_tuple (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).prime_weight_bound_of_uniform_estimate (b : ℝ≥0)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
