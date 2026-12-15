import P.ExistsCommonHomogeneousDenominator_M02339
import P.Algebraic_M91589

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1)

def packing_polynomial_relation_1 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.radial_contraction_and_connected → U.boundary_flag_compatible y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.EffectiveForm_1 Λ → ∃ g ∈ U.exists_spanning_families_of_power_bound (Λ + (n + 1 : ℝ) • exists_bounded_degree_map y), g ≠ 0

def valuation_continuity_condition : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.radial_contraction_and_connected → U.boundary_flag_compatible y → U.Indep (fun i x => y x (b i)) 1 →
  U.ExponentialIntegrabilityBounds y κ → (∀ ε > (0 : ℝ), U.EffectiveForm_1 (κ - exists_bounded_degree_map y + ε • U.α)) → U.EffectiveForm_1 ((e : ℝ) • exists_bounded_degree_map y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.derivation_coordinate_valuation ((j + n + 3 : ℝ) • κ - (j : ℝ) • exists_bounded_degree_map y), h ≠ 0

def continuous_valuation_extension_1 : Prop := uniform_flag_reconstruction fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.derivation_coordinate_valuation ((m : ℝ) • A.weighted_norm_mul_le U c - (j : ℝ) • exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.integral_polynomial_coefficient b) ^ m

def valuation_continuity_condition_1 : Prop := EquivariantRadialContraction → weighted_sq_integral_interpolation → quotient_differential_continuity_condition → packing_polynomial_relation_1
def continuous_valuation_condition : Prop := EquivariantRadialContraction → packing_polynomial_relation_1 → valuation_continuity_condition
def valuation_continuity_condition_3 : Prop := EquivariantRadialContraction → cusp_unit_continuity_and_equivariance → valuation_extension_condition_14 → smooth_atlas_of_local_series_growth → continuous_valuation_extension_1
def continuous_valuation_extension_condition : Prop := prime_absolute_value_condition_4 → number_field_valuation_hypothesis_5 → PoleBoundData → ContainsSpecialLinear_1 → projective_direction_relation → exists_clopen_chart_over_subalgebra → AuxiliaryPolynomialData → valuation_extension_condition_14 →
  smooth_atlas_of_local_series_growth → continuous_valuation_extension_1 → valuation_continuity_condition → exponential_integrability_flag_lifting → Positivity_1 → weighted_power_valuation_bound

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
