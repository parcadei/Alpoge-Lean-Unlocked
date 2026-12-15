module
public import P.NumberFieldPairHeight_M36319

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def number_field_height {K : Type} [Field K] [NumberField K] (a : K) : ℝ := formHeight_1 ![a]

def number_field_pair_height_2 {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := coordinate_height_2 ![1, u, w]

def ideal_height {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def ideal_parameter_bound_of_function (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def period_matrix_bound_principle : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    number_field_height a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    affineHeight_1 x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def ideal_norm_condition_31 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    number_field_height (a * b) ≤ number_field_height a + number_field_height b ∧
      number_field_height (a + b) ≤ number_field_height a + number_field_height b + Real.log 2

def ideal_height_condition_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), number_field_height (a ^ i) = |(i : ℝ)| * number_field_height a

def ideal_norm_bound_6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    number_field_height (x i / x j) ≤ affineHeight_1 x

def ideal_height_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → ideal_height a ≤ 2 * number_field_height a

def ideal_norm_condition_40 : Prop := ideal_norm_condition_31 ∧ ideal_height_condition_4 ∧ ideal_norm_bound_6 ∧ ideal_height_bound

def number_field_ideal_condition_52 : Prop := period_matrix_bound_principle → ideal_norm_condition_31
def uniform_ideal_bound_1 : Prop := period_matrix_bound_principle → ideal_height_condition_4
def ideal_height_condition_1 : Prop := period_matrix_bound_principle → ideal_norm_bound_6
def ideal_divisibility_condition_1 : Prop := period_matrix_bound_principle → ideal_height_bound

def ideal_bound_condition_1 (A : ℕ → ℕ → ℕ → ℕ) : Prop := uniform_independence_bound A → ternary_field_bound_spec A

def ideal_factorization_condition_38 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, number_field_ideal_property → exists_minimal_zero_subsum → ideal_bound_condition_1 A

end w_arith.Roth_1.Subspace_1
