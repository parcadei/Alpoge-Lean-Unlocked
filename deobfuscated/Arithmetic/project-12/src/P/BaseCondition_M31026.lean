import P.SeparatingFormFamily_M29179

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

def valuation_condition_10 : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u) →
  (∀ x d m i, (C.S x).w d (u m) < n746359 ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = n746359 ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ sum_109 L = 0 ∧ ∀ x, (∀ i, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u) →
    (∀ i j, i ≠ j → (C.S x).wei_121 (exists_integral_adjoint_separator D (u i / u j)) = L) ∧ (C.S x).wei_121 (recursive_weight_bound D u) ≤ (C.S x).wei_121 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).wei_121 (gram_form_eq_quadratic_of_sum D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def valuation_reduction_condition_2 : Prop := IterateGrowthBounds fun {K F} _ _ _ D u => IsCurveFunctionField K F → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : RootedValuationFamily D B T) L Θ, valuation_domain_1 D u ⊆ B → (∀ δ q, valuation_set D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, valuation_pair_condition_1 u (C.S x) L Θ ∧ ComplexPeriodPresentation u (C.S x) L Θ) →
    (∃ x d v, directional_valuation_condition_1 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < n746359 v u ∧
      (v (u 2) = v (u 3) → v (exists_integral_adjoint_separator D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, directional_valuation_condition_1 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ valuation_pow_degree_le_of_total_degree_le v u i = 8) ∨
      ∀ x, value_group_condition_1 u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ direction_threshold_condition u (C.S x) Θ d
def base_condition_1 : Prop := IsFiniteOrbitCover → local_section_bound → valuation_condition_10
def auxiliary_condition_27 : Prop := directional_valuation_identity → valuation_reduction_condition_2

end w_arith.distance_configuration_condition
