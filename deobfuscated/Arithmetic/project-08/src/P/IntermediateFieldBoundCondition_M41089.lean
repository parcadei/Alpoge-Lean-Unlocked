module
public import P.StandardMonomialFamily_M01572
public import P.DimensionBound_M66456

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def intermediate_field_growth_condition_4 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → D t = 1 → DegreeLe_1 P g →
    height_1 P ≤ H → SubmoduleLimitModel F t y g H f → ∀ m : ℕ,
      SubmoduleLimitModel F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def intermediate_field_bound_condition_1 : Prop := inverse_limit_model_bound → intermediate_field_growth_condition_4 fun g => dimension_bound_1^[4] (g + 1)

def intermediate_field_bound_19 : Prop := intermediate_field_bound_condition_1 → product_formula_condition_1

def product_formula_of_intermediate_extension : Prop := inverse_limit_model_bound → intermediate_field_bound_condition_1 →
  global_height_growth_of_absolute_height → product_formula_condition_1

end Corollaries_1.Curves_1
