import P.ValuativeMatrix_M72626

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)
open AbcStatement_1 (ht)
open Fintype (card)

def polynomial_height_condition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → exists_nonzero_vec_mul_place_bounds x V X

def is_absolutely_irreducible : Prop := siegel_generator_iteration_bounds → logarithmic_height_finite_place_condition → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → EtaleSolution 𝓛 c x V A →
    (∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) ≤ J → ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) →
    ∃ l, J ≤ hom_congruence_of_trace_nondegenerate 0 2 g * ht (x l)

def place_selection_height_lower_bound : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
  (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)) (sh : φ → ValuativeRankOneBounds ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S → (∀ w, sh (a w) = infinite_place_bounds_1 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    place_selection_height (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def polynomial_height_bound_1 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
  (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def number_field_polynomial_bound_9 : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → logarithmic_height_finite_place_condition →
  quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → local_section_absolute_value_condition → absolute_value_comparison_1 → bounded_valuation_weight_enumeration → polynomial_growth_condition_14 (hom_congruence_of_trace_nondegenerate 0 2)

end w_arith.FixedDegree_1
