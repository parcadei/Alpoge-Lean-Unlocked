import P.FieldValuedPoint_M60413

noncomputable section
namespace w_arith.LevelSeven_1
open Classical w_arith.PolyValuations w_arith.BaseValGeom Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := exists_integral_adjoint_separator D (u 1 / u 3)
def is_term_binary_apply : F := exists_integral_adjoint_separator D (u 0 / u 1) / lam D u
def eval_to_adjoin : F := sec_103 D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def local_parameter (c : F) : F := is_term_binary_apply D u + D (is_term_binary_apply D u) / lam D u + c * is_term_binary_apply D u ^ 2
def derivation_expansion_with_integral_remainder (c : F) : F := δ (is_term_binary_apply D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (is_term_binary_apply D u) / lam D u + c * is_term_binary_apply D u * 2 * eval_to_adjoin D δ u
def exists_auxiliary_polynomial_degree_bound : F := row_100 D u (fun i => D (D (u i))) 0
def ordered_tuple_of_valuation_lt : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def four_tuple_coordinates : Γ := w (u 0 * u 1 * u 3 * local_parameter D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def distinguished_value_2 : Γ := w (u 0 * u 1 * derivation_expansion_with_integral_remainder D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / n746359 w u ^ 2
def adjoint_conjugate_bracket_coordinates : Γ := if w (u 2) = w (u 3) then four_tuple_coordinates D w (ordered_tuple_of_valuation_lt w u) else four_tuple_coordinates D w (exi_116 (ordered_tuple_of_valuation_lt w u))
def distinguished_group_element : Γ := distinguished_value_2 D w δ (ordered_tuple_of_valuation_lt w u)
def analytic_jet_coordinates : Γ := max (distinguished_group_element D w δ u) (distinguished_group_element D w δ (exi_116 u))
def GradedOperatorExpansion (Θ : Γ) : Prop := w (u 3) = n746359 w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * is_term_binary_apply D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * eval_to_adjoin D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (ordered_tuple_of_valuation_lt w u)) = L ∧ w (u 0 + u 1) < n746359 w u ∧
  GradedOperatorExpansion D w δ (ordered_tuple_of_valuation_lt w u) Θ ∧ GradedOperatorExpansion D w δ (exi_116 (ordered_tuple_of_valuation_lt w u)) Θ
def valuation_domain_1 : Set F := exists_valuation_adapted_coordinates u ∪ {g | (∃ i j, g = exists_integral_adjoint_separator D (u i / u j)) ∨ g = exists_auxiliary_polynomial_degree_bound D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def valuation_set : Set F := bounded_multi_indices 100 (exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  eval_to_adjoin D δ (u ∘ σ) :: distinguished_field_element_5 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [local_parameter D (u ∘ σ) c, derivation_expansion_with_integral_remainder D δ (u ∘ σ) c])
variable (K) in
def valuation_order_condition_1 (r : ℤ) (v : Valuation F Γ) : Prop := Place_1 K v ∧ (∃ t, sum_109 (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : DirectionalValuationData 2 K F D)
def valuation_pair_condition_1 (L Θ : Γ) : Prop := L ≠ 0 ∧ sum_109 L = 0 ∧ Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ Θ ≤ S.wei_121 2 ∧ One D S.wei_121 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def value_group_condition_1 (Θ : Γ) : Prop := adjoint_conjugate_bracket_coordinates D S.wei_121 u ≤ S.wei_121 8 ^ 4 * Θ ^ 2 ∧ ∀ d, adjoint_conjugate_bracket_coordinates D (S.w d) u ≤ S.wei_121 8 ^ 4 * Θ ^ 2
def value_group_condition_2 (Θ : Γ) : Prop := S.wei_121 2 ^ 4 * Θ ^ 2 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u ∧ ∀ d, analytic_jet_coordinates D (S.w d) (S.δ d) u ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u
end

def RootedValuationFamily.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : RootedValuationFamily D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v wed_100 hb => have ⟨x, d, a, b⟩ := C.marks v wed_100 hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def valuation_exponent_sum_dvd_eight_or_all_zero : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => RegularDerivation D → indexed_field_valuation_comparison D → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, valuation_order_condition_1 K u 1 v → ∀ v', Place_1 K v' → (∃ t, sum_109 (v' t) = 1) → ∑ i, valuation_pow_degree_le_of_total_degree_le v' u i ∣ 8 ∨ ∀ i, valuation_pow_degree_le_of_total_degree_le v' u i = 0
def excludes_valuation_order_seven : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => indexed_field_valuation_comparison D → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ valuation_order_condition_1 K u 7 v

def universal_directional_condition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DirectionalValuationData 2 K F D → Γ → Prop) : Prop :=
  IterateGrowthBounds fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationData 2 K F D) L Θ, valuation_pair_condition_1 u S L Θ → P u S Θ
def directional_estimate_principle (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → DirectionalValuationData 2 K F D) → Γ → Prop) : Prop :=
  IterateGrowthBounds fun {K _} _ _ _ D u => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, valuation_domain_1 D u ⊆ B →
    ∀ (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) L Θ, (∀ x, valuation_pair_condition_1 u (C.S x) L Θ) → P u C.S Θ

def local_section_bound : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => relation_action_condition u C ∅ ∧ ∀ x d k,
  integral_field_realization_norm_of_coords D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u
def archimedean_bound : Prop := universal_derivation_condition fun {_ _} _ _ _ {_} u {_} C => ∀ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, valuation_pair_condition_1 u (C.S y) L Θ
def finite_valuation_condition_33 : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, eta_100 (max (adjoint_conjugate_bracket_coordinates D (S.w d) u) (S.wei_121 8 ^ 4 * Θ ^ 2)) = eta_100 (max (adjoint_conjugate_bracket_coordinates D S.wei_121 u) (S.wei_121 8 ^ 4 * Θ ^ 2))) ∧
  (S.wei_121 8 ^ 4 * Θ ^ 2 < adjoint_conjugate_bracket_coordinates D S.wei_121 u → (∀ d, adjoint_conjugate_bracket_coordinates D (S.w d) u ≤ adjoint_conjugate_bracket_coordinates D S.wei_121 u) → ∀ d, adjoint_conjugate_bracket_coordinates D (S.w d) u = adjoint_conjugate_bracket_coordinates D S.wei_121 u)
def invariant_family_valued_field_condition : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → (TranslatedFrame u S → S.wei_121 2 ^ 4 * Θ ^ 2 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ Y < max (analytic_jet_coordinates D S.wei_121 S.δ0 u) (S.wei_121 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, exi_116 u],
    eta_100 (max (distinguished_group_element D (S.w d) (S.δ d) b) Y) = eta_100 (max (distinguished_group_element D S.wei_121 S.δ0 b) Y)
def directional_group_element_eq_analytic_jet : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → value_group_condition_2 u S Θ → ¬ TranslatedFrame u S → ∀ b ∈ [u, exi_116 u],
  distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u → ∀ d, distinguished_group_element D (S.w d) (S.δ d) b = analytic_jet_coordinates D S.wei_121 S.δ0 u
def valuation_field_principle_1 : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → value_group_condition_2 u S Θ → TranslatedFrame u S →
  ∃ b ∈ [u, exi_116 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ distinguished_group_element D (S.w d) (S.δ d) b = analytic_jet_coordinates D S.wei_121 S.δ0 u
def local_valuation_hypothesis_1 : Prop := universal_directional_condition fun {K _} _ _ _ {D} u S _ => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  directional_condition S q (valuation_set D (S.δ d) u) d → 0 ≤ sum_109 (adjoint_conjugate_bracket_coordinates D (S.w d) u) ∧ ∀ b ∈ [ordered_tuple_of_valuation_lt (S.w d) u, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)],
    sum_109 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ sum_109 (distinguished_value_2 D (S.w d) (S.δ d) b) ∧
    (8 ∣ sum_109 (S.w d (b 0 / b 1)) → 0 ≤ sum_109 (S.w d (b 0 / b 1 * is_term_binary_apply D b ^ 8)) ∧
      0 ≤ sum_109 (S.w d (b 0 / b 1 * eval_to_adjoin D (S.δ d) b ^ 8))) ∧ (sum_109 (S.w d (b 0 / b 1)) ≠ 0 →
    (distinguished_value_2 D (S.w d) (S.δ d) b ≠ 0 → sum_109 (distinguished_value_2 D (S.w d) (S.δ d) b) = 0 → sum_109 (S.w d (b 0 / b 1)) = 8 ∧
      distinguished_value_2 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (is_term_binary_apply D b * eval_to_adjoin D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      adjoint_conjugate_bracket_coordinates D (S.w d) u = S.w d (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (adjoint_conjugate_bracket_coordinates D (S.w d) u ≠ 0 → sum_109 (adjoint_conjugate_bracket_coordinates D (S.w d) u) = 0 → sum_109 (S.w d (b 0 / b 1)) = 8 ∧
      adjoint_conjugate_bracket_coordinates D (S.w d) u = S.w d (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def finite_valuation_condition_3 : Prop := directional_estimate_principle fun {_ _} _ _ _ {D _} u S Θ => (∀ x, value_group_condition_1 u (S x) Θ) ∨
  (exists_auxiliary_polynomial_degree_bound D u ≠ 0 ∧ D (exists_auxiliary_polynomial_degree_bound D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).wei_121 2 ^ 7 < Θ)
def not_forall_rooted_valuation_thresholds : Prop := directional_estimate_principle fun u S Θ => ¬ ∀ x, value_group_condition_1 u (S x) Θ
def Count_1 : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => RegularDerivation D → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → exists_auxiliary_polynomial_degree_bound D u ≠ 0 →
  D (exists_auxiliary_polynomial_degree_bound D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, Place_1 K v → (∃ t, sum_109 (v t) = 1) →
    ∑ i, valuation_pow_degree_le_of_total_degree_le v u i ∣ 8 ∨ ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0

def valuation_sum_condition : Prop := relation_action_and_interpolation_estimate → fiber_sum_number_field_polynomial_condition → polynomial_valuation_reduction_condition → polynomial_valuation_integrality_condition → polynomial_valuation_order_condition → excludes_metric_interpolant_of_binary_value → local_section_bound
def number_field_abs_comparison_condition : Prop := IsFiniteOrbitCover → local_section_bound → archimedean_bound
def finite_valuation_condition_31 : Prop := finite_valuation_condition_33 → local_valuation_hypothesis_1 → finite_valuation_condition_3
def field_valuation_condition_20 : Prop := invariant_family_valued_field_condition → directional_group_element_eq_analytic_jet → valuation_field_principle_1 → local_valuation_hypothesis_1 → not_forall_rooted_valuation_thresholds
def wronskian_bounds_of_chart_conditions : Prop := archimedean_bound → finite_valuation_condition_3 → not_forall_rooted_valuation_thresholds → Count_1 → valuation_exponent_sum_dvd_eight_or_all_zero ∧ excludes_valuation_order_seven

end w_arith.LevelSeven_1
