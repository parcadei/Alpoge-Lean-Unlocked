import P.FinitelyIndexedField_M53980

noncomputable section
namespace w_arith.LevelSeven_1
open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv

def fourteen_le_nat_degree_add_of_seventh_pow_dvd (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def square_corner_absolute_value_condition : Prop := ∀ (k : Type) [Field k] [CharZero k], fourteen_le_nat_degree_add_of_seventh_pow_dvd k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def four_integer_conditions (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, Place_1 K v → (∃ t, sum_109 (v t) = 1) → ∀ i, P i (valuation_pow_degree_le_of_total_degree_le v u i)
def binary_value_condition_1 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def quadruple_valuation_condition (v : Valuation F Γ) : Prop := Place_1 K v ∧ (∃ t, sum_109 (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (exists_integral_adjoint_separator D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : DirectionalValuationData 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def TranslatedFrame : Prop := ∃ i j, S.wei_121 (u i) = n746359 S.wei_121 u ∧ ∀ c : K, ¬ S.wei_121 (u j / u i - algebraMap K F c) < 1
def finsum_over_fiber_eq_base_add_ite (d : S.Dir) : ℤ := sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, finsum_over_fiber_eq_base_add_ite u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, finsum_over_fiber_eq_base_add_ite u S d = 0
def Type_sym (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
  (k ∉ I → ∃ Y, sum_109 Y = 0 ∧ integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u)
end

def IterateGrowthBounds (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), Com_101 D u → P D u
def excludes_binary_exponent_divisibility : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => indexed_field_valuation_comparison D → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, binary_value_condition_1 k → ¬ four_integer_conditions K u fun i e => (k i : ℤ) ∣ e
def weighted_valuation_condition_2 : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => indexed_field_valuation_comparison D → four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ quadruple_valuation_condition D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  IterateGrowthBounds fun D u => ∀ w δ q, w 2 < 1 → WeightedFiberEstimate 2 w δ → QuadraticValuationEstimates w δ q → P D u w δ q
def box_parametrization_principle (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : DirectionalValuationData 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  IterateGrowthBounds fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationData 2 K F D) q0 q, (∃ t, FinitelyIndexedField S t) → QuadraticValuationEstimates S.wei_121 S.δ0 q0 →
    (∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) → P u S q0 q
def universal_derivation_condition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    RootedValuationFamily D B (fun δ q => valuation_locus D δ q u) → Prop) : Prop :=
  IterateGrowthBounds fun {K _} _ _ _ D u => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, exists_valuation_adapted_coordinates u ⊆ B →
    ∀ C : RootedValuationFamily D B (fun δ q => valuation_locus D δ q u), P u C

def adapted_rat_func_place_parameters : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : DirectionalValuationData 2 K (RatFunc K) D), D RatFunc.X = 1 → S.is_adapted_family → (∃ t, FinitelyIndexedField S t) ∧ ∀ d, ∃ t, place_parameter_condition (S.w d) t
def fiber_valuation_condition : Prop := IterateGrowthBounds fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → WeightedFiberEstimate 2 w δ → place_parameter_condition w t →
  ∃ q, QuadraticValuationEstimates w δ q
def EquivariantRadialContraction : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (gram_form_eq_quadratic_of_sum D δ q (-1) h - exists_integral_adjoint_separator D h ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 ∧
  w (gram_form_eq_quadratic_of_sum D δ q h h - exists_integral_adjoint_separator D h ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h - h * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g)) ≤
      w 2 * max (w (sec_103 D δ g (1 + h))) (w (exists_integral_adjoint_separator D g)) * w (exists_integral_adjoint_separator D g))
def LocalGeneratingSystemBounds : Prop := Val fun D u w δ q => w (u 3) = n746359 w u →
  w (u 1 * sec_103 D δ (u 1 / u 3) (u 2 / u 3) + u 0 * sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * exists_integral_adjoint_separator D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * transfer_derivation_bounds D δ q u + u 0 ^ 2 * transfer_derivation_bounds D δ q (u ∘ swap 0 1) - u 0 * u 1 * exists_integral_adjoint_separator D (u 2 / u 3) * recursive_weight_bound D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * exists_integral_adjoint_separator D (u 2 / u 3))) ^ 2
def directional_gram_form_sub_bound : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.wei_121 (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) g h - gram_form_eq_quadratic_of_sum D S.δ0 q0 g h) ≤ S.wei_121 2 * size D S.wei_121 S.δ0 g h ^ 2
def valuation_extension_hypothesis : Prop := Val fun D u w δ _ => arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u) ∧
  (o153732 D w u < f670928 D w u → arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u)
def pol_101 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S _ _ => ∀ d, eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u)
def number_field_tuple_bound : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ valuation_constraint D w δ q (u ∘ σ) E) ∧
  ∀ E, valuation_constraint D w δ q u E → exists_fixed_tripotent_of_idempotent w u E ≤ arithmetic_compatibility_of_three_comparisons D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → valuation_constraint D w δ q (u ∘ σ) E' →
    exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u
def FiltrationPairAgreement : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  valuation_constraint D S.wei_121 S.δ0 q0 u E → valuation_constraint D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  exists_fixed_tripotent_of_idempotent S.wei_121 u (E - E') ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u
def intermediate_integrality_condition_1 : Prop := Val fun D u w δ q => wit_100 D w δ q u → o153732 D w u < f670928 D w u →
  o153732 D w u < scaled_from_cols_weight_le w u ^ 2 * f670928 D w u ∧ (¬ SquareCornerBounds D w u → scaled_from_cols_weight_le w u < 1 ∧ arithmetic_compatibility_of_three_comparisons D w δ u = (scaled_from_cols_weight_le w u * f670928 D w u) ^ 14) ∧
  (SquareCornerBounds D w u → arithmetic_compatibility_of_three_comparisons D w δ u = (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8 ∧ valuation_threshold_1 D w δ u < scaled_from_cols_weight_le w u * f670928 D w u ∧
    (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u ∧
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
def polynomial_valuation_bound_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S q0 _ => ¬ wit_100 D S.wei_121 S.δ0 q0 u → Sub u S
def polynomial_valuation_comparison_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S q0 _ => wit_100 D S.wei_121 S.δ0 q0 u → ¬ exists_transformed_value_lt_threshold D S.wei_121 u → ¬ pair_sum_valuation_lt_threshold S.wei_121 u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ exists_transformed_value_lt_threshold D (S.w d) u) ∧ (TranslatedFrame u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def polynomial_valuation_extension_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S q0 _ => wit_100 D S.wei_121 S.δ0 q0 u → ¬ exists_transformed_value_lt_threshold D S.wei_121 u → pair_sum_valuation_lt_threshold S.wei_121 u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ exists_transformed_value_lt_threshold D (S.w d) u)
def box_parametrization_vanishing_condition : Prop := box_parametrization_principle fun {K F} _ _ _ {D} u S q0 _ => wit_100 D S.wei_121 S.δ0 q0 u → o153732 D S.wei_121 u < f670928 D S.wei_121 u →
  Sub u S ∧ (Flat u S → S.wei_121 (u 0) = S.wei_121 (u 1) → S.wei_121 (u 0) < n746359 S.wei_121 u →
    (∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def pol_109 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S _ q => ∀ d B, exists_valuation_adapted_coordinates u ⊆ B → (S.IndependentTriple B d → 0 ≤ finsum_over_fiber_eq_base_add_ite u S d) ∧
  (directional_base_condition S (q d) B d → ∀ k, 0 ≤ sum_109 (integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k))
def pol_112 : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), Place_1 K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → n ≤ sum_109 (v (D g))) ∧ n - e ≤ sum_109 (v (D g)) - sum_109 (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ a ≤ valuation_pow_degree_le_of_total_degree_le v u i) → (∀ g ∈ valuation_monomial_lt_comparison D δ u, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ sum_109 (arithmetic_compatibility_of_three_comparisons D w δ u)
def uniformizer_condition_1 : Prop := box_parametrization_principle fun {K _} _ _ _ {D} u S _ q => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  directional_condition S (q d) (valuation_locus D (S.δ d) (q d) u) d → integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ sum_109 (integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k) ∧
  (sum_109 (integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ valuation_pow_degree_le_of_total_degree_le (S.w d) u i)
def com_104 : Prop := IterateGrowthBounds fun D u => ∀ w w' δ q, ((∀ g ∈ valuation_monomial_lt_comparison D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ valuation_monomial_lt_comparison D δ u, arithmetic_compatibility_of_three_comparisons D w δ u = w g ∧ arithmetic_compatibility_of_three_comparisons D w' δ u = w' g) ∧ valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u ∧
  ((∀ g ∈ valuation_locus D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (integral_field_realization_norm_of_coords D w δ q u k = 0 ∧ integral_field_realization_norm_of_coords D w' δ q u k = 0) ∨ ∃ g ∈ valuation_locus D δ q u, integral_field_realization_norm_of_coords D w δ q u k = w g ∧ integral_field_realization_norm_of_coords D w' δ q u k = w' g)
def coordinate_height_bound : Prop := box_parametrization_principle fun u S _ _ => Sub u S
def field_point_valuation_polynomial_condition : Prop := IterateGrowthBounds fun {K F} _ _ _ D _ => ∀ (S : DirectionalValuationData 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  direction_set_condition_1 S X → S.wei_121 g = 1 → (∀ a : K, ¬ S.wei_121 (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.wei_121 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.wei_121 (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (sum_109 (S.w d g) < 0 → (l : ℤ) ∣ sum_109 (S.w d g)) ∧ ∀ i, 0 < sum_109 (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ sum_109 (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def monomial_comparison_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → Type_sym u S q I → TranslatedFrame u S →
  (∀ d, f670928 D (S.w d) u ≤ f670928 D S.wei_121 u) → ∃ σ : Perm (Fin 4), o153732 D S.wei_121 (u ∘ σ) < f670928 D S.wei_121 u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def FieldValuedPoint : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, quadruple_valuation_condition D u v → valuation_operator_compatibility 2 K (valuation_locus D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u < integral_field_realization_norm_of_coords D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
def is_metric_interpolant (k : Fin 4 → ℕ) : Prop := ∀ x d, directional_condition (C.S x) (C.q x d) (valuation_locus D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ valuation_pow_degree_le_of_total_degree_le ((C.S x).w d) u i
def relation_action_condition (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u = X) ∧ ∀ x, Type_sym u (C.S x) (C.q x) I
end

def relation_action_and_interpolation_estimate : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => (∃ I, relation_action_condition u C I) ∧ (is_metric_interpolant u C (fun _ => 7) ∨ ∀ x d k,
  integral_field_realization_norm_of_coords D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u)
def fiber_sum_number_field_polynomial_condition : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → relation_action_condition u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  TranslatedFrame u (C.S x) ∧ o153732 D (C.S x).wei_121 (u ∘ σ) < f670928 D (C.S x).wei_121 u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def polynomial_valuation_reduction_condition : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => relation_action_condition u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  TranslatedFrame u (C.S x) → ¬ o153732 D (C.S x).wei_121 (u ∘ σ) < f670928 D (C.S x).wei_121 u
def polynomial_valuation_integrality_condition : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, relation_action_condition u C {σ 0, σ 1} →
  TranslatedFrame u (C.S x) → ¬ o153732 D (C.S x).wei_121 (u ∘ σ) < f670928 D (C.S x).wei_121 u
def polynomial_valuation_order_condition : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => relation_action_condition u C ∅ → (∃ x, ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u) →
  ∀ k, binary_value_condition_1 k → ¬ is_metric_interpolant u C k
def excludes_metric_interpolant_of_binary_value : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => relation_action_condition u C ∅ → (∀ x, exists_transformed_value_lt_threshold D (C.S x).wei_121 u) →
  ∀ k, binary_value_condition_1 k → ¬ is_metric_interpolant u C k

def NaturalScalarFamilyCondition : Prop := fiber_valuation_condition ∧ EquivariantRadialContraction ∧ LocalGeneratingSystemBounds ∧ directional_gram_form_sub_bound
def Loc : Prop := NaturalScalarFamilyCondition ∧ valuation_extension_hypothesis ∧ pol_101 ∧ number_field_tuple_bound ∧ FiltrationPairAgreement ∧ intermediate_integrality_condition_1
def IsFiniteOrbitCover : Prop := Loc ∧ polynomial_valuation_bound_condition ∧ polynomial_valuation_comparison_condition ∧ polynomial_valuation_extension_condition ∧ box_parametrization_vanishing_condition ∧ coordinate_height_bound ∧ pol_109 ∧ pol_112 ∧ uniformizer_condition_1 ∧ com_104
def valued_subfield_hypothesis_1 : Prop := EquivariantRadialContraction → LocalGeneratingSystemBounds
def valued_subfield_condition_2 : Prop := NaturalScalarFamilyCondition → valuation_extension_hypothesis
def polynomial_valuation_hypothesis_2 : Prop := NaturalScalarFamilyCondition → valuation_extension_hypothesis → pol_101
def tuple_bound_of_parametric_data_and_extension : Prop := NaturalScalarFamilyCondition → valuation_extension_hypothesis → number_field_tuple_bound
def valuation_comparison_condition_44 : Prop := NaturalScalarFamilyCondition → valuation_extension_hypothesis → number_field_tuple_bound → FiltrationPairAgreement
def intermediate_field_independence_condition_2 : Prop := NaturalScalarFamilyCondition → valuation_extension_hypothesis → intermediate_integrality_condition_1
def polynomial_valuation_condition_45 : Prop := valuation_extension_hypothesis → polynomial_valuation_bound_condition → polynomial_valuation_comparison_condition → polynomial_valuation_extension_condition → box_parametrization_vanishing_condition → coordinate_height_bound
def logarithmic_sum_bound : Prop := discriminant_error_bound → adapted_rat_func_place_parameters → IsFiniteOrbitCover → fourteen_le_nat_degree_add_of_seventh_pow_dvd (PadicAlgCl 2)
def absolute_valuation_bound : Prop := fourteen_le_nat_degree_add_of_seventh_pow_dvd (PadicAlgCl 2) → square_corner_absolute_value_condition
def valuation_bounds_of_height_lift : Prop := relation_action_and_interpolation_estimate → fiber_sum_number_field_polynomial_condition → polynomial_valuation_reduction_condition → polynomial_valuation_integrality_condition → polynomial_valuation_order_condition → excludes_metric_interpolant_of_binary_value → com_104 → FieldValuedPoint → excludes_binary_exponent_divisibility ∧ weighted_valuation_condition_2
def valuation_polynomial_condition_21 : Prop := Loc → polynomial_valuation_bound_condition
def valuation_specialization_condition : Prop := Loc → polynomial_valuation_comparison_condition
def directional_polynomial_condition : Prop := Loc → polynomial_valuation_extension_condition
def valuation_lifting_condition_12 : Prop := Loc → box_parametrization_vanishing_condition
def valuation_extension_condition_210 : Prop := Loc → monomial_comparison_condition
def polynomial_valuation_condition_6 : Prop := Loc → FieldValuedPoint
def polynomial_valuation_condition_15 : Prop := IsFiniteOrbitCover → relation_action_and_interpolation_estimate
def polynomial_condition_of_eval_height_bound : Prop := IsFiniteOrbitCover → monomial_comparison_condition → fiber_sum_number_field_polynomial_condition
def global_polynomial_estimate : Prop := IsFiniteOrbitCover → polynomial_valuation_reduction_condition
def local_polynomial_estimate : Prop := IsFiniteOrbitCover → polynomial_valuation_integrality_condition
def valuation_compatibility_condition_14 : Prop := IsFiniteOrbitCover → field_point_valuation_polynomial_condition → polynomial_valuation_order_condition
def directional_estimate_condition : Prop := IsFiniteOrbitCover → field_point_valuation_polynomial_condition → excludes_metric_interpolant_of_binary_value

theorem arithmetic_growth_of_auxiliary_bounds (l : discriminant_error_bound) (a1 : adapted_rat_func_place_parameters) (a2 : fiber_valuation_condition) (a3 : EquivariantRadialContraction) (le_one_sub_inv_mul : valued_subfield_hypothesis_1) (iterate_two_pow_le_ack : directional_gram_form_sub_bound) (evr_100 : valued_subfield_condition_2)
    (blm_100 : polynomial_valuation_hypothesis_2) (def_100 : tuple_bound_of_parametric_data_and_extension) (par_102 : valuation_comparison_condition_44) (auxiliary_height_bound : intermediate_field_independence_condition_2) (c1 : valuation_polynomial_condition_21) (c2 : valuation_specialization_condition)
    (curve_point_vanishing_of_fiber_hypotheses : directional_polynomial_condition) (integer_ring_criterion_of_saturation : valuation_lifting_condition_12) (curve_point_bound_of_auxiliary_bounds : polynomial_valuation_condition_45) (d1 : pol_109) (d2 : pol_112) (d3 : uniformizer_condition_1)
    (analytic_complexity_bound : com_104) (e1 : logarithmic_sum_bound) (e2 : absolute_valuation_bound) (f1 : field_point_valuation_polynomial_condition) (f2 : valuation_extension_condition_210) (map_ring_bifiltration_exp_mul_exp : polynomial_valuation_condition_6)
    (g1 : polynomial_valuation_condition_15) (g2 : polynomial_condition_of_eval_height_bound) (lift_compatibility_of_intertwining : global_polynomial_estimate) (level_subgroup_of_matrix_and_polynomial : local_polynomial_estimate)
    (polynomial_bound_of_joint_filtration : valuation_compatibility_condition_14) (determinant_bounds_of_local_subgroups : directional_estimate_condition) (continuous_polynomial_of_lie_reduction : valuation_bounds_of_height_lift) : square_corner_absolute_value_condition ∧ excludes_binary_exponent_divisibility ∧ weighted_valuation_condition_2 :=
  have A : NaturalScalarFamilyCondition := ⟨a2, a3, le_one_sub_inv_mul a3, iterate_two_pow_le_ack⟩
  have L : Loc := ⟨A, evr_100 A, blm_100 A (evr_100 A), def_100 A (evr_100 A), par_102 A (evr_100 A) (def_100 A (evr_100 A)), auxiliary_height_bound A (evr_100 A)⟩
  have G : IsFiniteOrbitCover := ⟨L, c1 L, c2 L, curve_point_vanishing_of_fiber_hypotheses L, integer_ring_criterion_of_saturation L, curve_point_bound_of_auxiliary_bounds (evr_100 A) (c1 L) (c2 L) (curve_point_vanishing_of_fiber_hypotheses L) (integer_ring_criterion_of_saturation L), d1, d2, d3, analytic_complexity_bound⟩
  ⟨e2 (e1 l a1 G), continuous_polynomial_of_lie_reduction (g1 G) (g2 G (f2 L)) (lift_compatibility_of_intertwining G) (level_subgroup_of_matrix_and_polynomial G) (polynomial_bound_of_joint_filtration G f1) (determinant_bounds_of_local_subgroups G f1) analytic_complexity_bound (map_ring_bifiltration_exp_mul_exp L)⟩

end w_arith.LevelSeven_1
