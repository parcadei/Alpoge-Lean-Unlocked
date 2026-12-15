module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def dimension_bound_1 (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def submodule_limit_add_mul_bounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), SubmoduleLimitModel F t y g H a → SubmoduleLimitModel F t y g H b →
    SubmoduleLimitModel F t y (dimension_bound_1 g) (dimension_bound_1 g * (1 + H)) (a + b) ∧
      SubmoduleLimitModel F t y (dimension_bound_1 g) (dimension_bound_1 g * (1 + H)) (a * b)

def inverse_limit_model_bound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), IntegralProjectiveFamily P t y → DegreeLe_1 P g → height_1 P ≤ H →
    SubmoduleLimitModel F t y g H a → SubmoduleLimitModel F t y (dimension_bound_1 g) (dimension_bound_1 g * (1 + H)) a⁻¹

def field_extension_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), IntegralProjectiveFamily P t y → D t = 1 →
    DegreeLe_1 P g → height_1 P ≤ H → SubmoduleLimitModel F t y g H a →
      SubmoduleLimitModel F t y (dimension_bound_1^[3] (g + 1)) (dimension_bound_1^[3] (g + 1) * (1 + H)) (D a)

def intermediate_height_condition_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → DegreeLe_1 P g → SubmoduleLimitModel F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def field_generator_condition_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → DegreeLe_1 P g → SubmoduleLimitModel F t y g H a →
    {O : poi_100 F K | ¬ (a ∈ O.1 ∧ ht (value_1 O a) ≤
      dimension_bound_1 g * (1 + H + ht (value_1 O t) + ht (value_1 O y)))}.encard ≤ dimension_bound_1 g

def period_extension_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → DegreeLe_1 P g → SubmoduleLimitModel F t y g H a →
    a ≠ 0 → {O : poi_100 F K | value_1 O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def intermediate_degree_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), IntegralProjectiveFamily P t y →
    D t = 1 → DegreeLe_1 P g → height_1 P ≤ H → SubmoduleLimitModel F t y g H a → SubmoduleLimitModel F t y g H b → D a ≠ 0 →
      {O : poi_100 F K | (dimension_bound_1^[2] g : ℝ) * (1 + H + ht (value_1 O a)) <
        ht (value_1 O b)}.encard ≤ dimension_bound_1^[2] g

def uniform_extension_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), IntegralProjectiveFamily P t y → D t = 1 → DegreeLe_1 P g →
    {O : poi_100 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ dimension_bound_1 g

def intermediate_degree_condition_2 : Prop := submodule_limit_add_mul_bounds → inverse_limit_model_bound → field_extension_condition
def intermediate_height_bound : Prop := ded_100 → field_generator_condition_2
def intermediate_extension_condition : Prop := ded_100 → intermediate_height_condition_1 → period_extension_condition
def intermediate_generator_condition : Prop := ded_100 → intermediate_height_condition_1 → intermediate_degree_condition
def intermediate_basis_condition : Prop := ded_100 → period_extension_condition → uniform_extension_condition

def intermediate_uniform_bound : Prop := submodule_limit_add_mul_bounds → inverse_limit_model_bound → field_extension_condition → field_generator_condition_2 →
  period_extension_condition → intermediate_degree_condition → uniform_extension_condition → ∀ G G', Lift G G' → chart_representation_and_extension_laws G'

end Corollaries_1.Curves_1
