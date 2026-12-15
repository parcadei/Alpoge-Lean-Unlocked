module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def number_field_polynomial_growth (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : poi_100 F K), Sized_1 𝓑 P₀ y g H →
    Int_103 𝓑 y H O → ∀ l (k : ℕ), ht (value_1 O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def arithmetic_polynomial_bound_condition : Prop := ded_100 → ∀ G G' : ℕ → ℕ, Lift G G' → chart_representation_and_extension_laws G → number_field_polynomial_growth G'

def arithmetic_specialization_condition : Prop := ded_100 → ∀ G G' : ℕ → ℕ, Lift G G' → chart_representation_and_extension_laws G → number_field_polynomial_growth G →
  global_height_bound G'

end Corollaries_1.Curves_1
