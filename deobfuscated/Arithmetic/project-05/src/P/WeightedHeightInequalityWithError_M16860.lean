module
public import P.DiagonalGrowthBound_M77528
public import P.IsDedekindBound_M41487
public import P.RelativeFunctionDegree_M46178

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

def weighted_height_inequality_with_error (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), genus_field_condition g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, Exceptional_1 (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ number_field_pair_height_1 p q z w + G g

open scoped Classical in
def finite_field_family_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        number_field_pair_height_1 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def fin_106 : Prop := ∀ G G', Lift G G' → valuation_condition_on_number_fields_2 → finite_field_family_bound G'

def number_field_card_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    genus_field_condition g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        Exceptional_1 (G g) ![z, τ z] ∨ ht z ≤ G g

def number_field_finiteness_condition : Prop :=
  ∀ G G', Lift G G' → weighted_height_inequality_with_error G → finite_field_family_bound G → number_field_card_bound G'

def field_family_size_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      Exceptional_1 g ![(x : F) + c + j * y, (x : F) + c - j * y] → Exceptional_1 (G g) ![x, y]

def field_family_uniformity_condition : Prop :=
  ∀ G G', Lift G G' → arithmetic_place_condition_1 → prime_growth_condition G → dedekind_sequence_bound G →
    field_family_size_bound G'

def finite_extension_family_condition : Prop :=
  ∀ G G', Lift G G' → arithmetic_place_condition_1 → number_field_card_bound G → field_family_size_bound G →
    polynomial_complexity_bound_condition G'

def number_field_finite_set_hypothesis : Prop :=
  ∀ B, polynomial_complexity_bound_condition B → uniform_planar_bound B ∧ bounded_elimination_condition (B 1)

end Corollaries_1.NumberFieldPolynomials_4
