module
public import P.IsDefinedOverSubfield_M76684

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
open NumberField Module Polynomial AbcStatement_1 Corollaries_1.Curves_1

def uniform_plane_curve_bound : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), IsCurveFunctionField k K → IntegralProjectiveFamily G t y → DegreeLe_1 G n →
    (poi_100 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (poi_100 k K).encard + c) ∧ prime_matrix_condition_of_siegel_geometry k K ≤ c

def polynomial_root_condition_2 : Prop := uniform_plane_curve_bound → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => C * (1 + L)) → (∀ d, extension_error_condition n {d} fun C L => C * (1 + L)) → sharp_uniform_mordell_bound

def polynomial_coefficient_condition_19 : Prop := uniform_plane_curve_bound → ∀ n, exponent_growth_condition n →
  (CountingScaleBounds Set.univ fun C L => C * (1 + L)) → (extension_error_condition n Set.univ fun C L => C * (1 + L)) → uniform_mordell_count_condition

def polynomial_evaluation_bound_2 : Prop := uniform_plane_curve_bound → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => L + C) → (∀ d, extension_error_condition n {d} fun C L => L + C) → sharp_mordell_count_condition_1

def polynomial_factor_bound : Prop := uniform_plane_curve_bound → sharp_mordell_count_condition_1 → uniform_plane_curve_point_bound

end w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
