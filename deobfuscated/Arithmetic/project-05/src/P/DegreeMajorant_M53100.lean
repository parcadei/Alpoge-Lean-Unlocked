module
public import P.FieldHeightBound_M04249
public import P.ProjectiveEndomorphismLowerBound_M77287

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Module Height

def extension_constant_spec (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def extension_growth_condition (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def subfield_constant_spec (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def number_field_uniform_bound_1 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def intermediate_field_threshold_1 (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def degree_majorant (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def combined_degree_bound (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def quadratic_combined_degree_bound (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + combined_degree_bound A C d + combined_degree_bound A C d * combined_degree_bound A C d * d)

def degree_majorant_1 (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  quadratic_combined_degree_bound A C d * g d + quadratic_combined_degree_bound A C d + 1

def intermediate_field_condition_47 : Prop := extension_growth_condition (degree_majorant field_height_bound_2)

def intermediate_field_criterion_1 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (A d n)) →
    extension_constant_spec C →
      number_field_uniform_bound_1 (degree_majorant_1 A C (degree_majorant field_height_bound_2))

def number_field_extension_condition_4 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (A d n)) →
    extension_constant_spec C →
      intermediate_field_threshold_1 (degree_majorant_1 A C (degree_majorant field_height_bound_2))

def intermediate_field_condition_56 : Prop :=
  Computable (degree_majorant field_height_bound_2) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (degree_majorant_1 A C (degree_majorant field_height_bound_2))

def extension_growth_of_degree_majorant : Prop :=
  ∀ B : ℕ → ℕ → ℕ, bounded_log_height_encard_bound B → extension_growth_condition (degree_majorant B)

def subfield_constant_of_extension_growth : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → global_order_condition →
    extension_constant_spec C → extension_growth_condition g → (∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (A d n)) →
      subfield_constant_spec (degree_majorant_1 A C g)

def number_field_tower_condition_4 : Prop :=
  ∀ C : ℕ → ℕ, number_field_prime_condition_14 → subfield_constant_spec C → number_field_uniform_bound_1 C

def intermediate_field_condition_1 : Prop :=
  ∀ C : ℕ → ℕ, subfield_constant_spec C → intermediate_field_threshold_1 C

end Corollaries_1
