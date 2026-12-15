import P.ExistsUniformLocalOscillationBound_M58569
import P.NumberFieldCoordinateConditions_M85346

noncomputable section
namespace w_arith.ExtValProp
open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

def finite_primitive_odd_diagonal_octic_solutions : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def four_term_equation_condition_3 : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def TranslatedFrame : Prop := ∃ i j, S.wei_121 (a i) = n746359 S.wei_121 a ∧ ∀ c : K, ¬ S.wei_121 (a j / a i - algebraMap K F c) < 1
def derivation_scalar_integrality : Prop := X ≠ 0 ∧ sum_109 X = 0 ∧ valuation_parameter_1 D S.wei_121 S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := derivation_scalar_integrality S a ζ X ∧ valuation_parameter_1 D S.wei_121 S.δ0 a ζ = X ^ 2 ∧ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ ≤ S.wei_121 2 * X ∧
  ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ sum_109 X = 0 ∧ Full_1 D S.wei_121 S.δ0 a X ∧ ∀ d, Full_1 D (S.w d) (S.δ d) a X
def analytic_local_section_condition_1 (L : Γ) : Prop := derivation_embedding_entry D S.wei_121 a = L ∧ (∀ d, derivation_embedding_entry D (S.w d) a = L) ∧
  (S.wei_121 (a 0) = S.wei_121 (a 1) → S.wei_121 (a 2) = S.wei_121 (a 3) →
    ∃ κ : K, S.wei_121 (lam D a - algebraMap K F κ) < S.wei_121 (algebraMap K F κ))
def admissible_direction (d : S.Dir) : Prop := SquareCornerBounds (S.w d) a ∧ sum_109 (e721402 (S.w d) a) < 0
def quartic_coordinate_condition (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, Place_1 K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = n746359 u a
end

def box_parametrization_principle (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    DirectionalValuationData 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → Com_101 D a → P S a (algebraMap K F z) X

def Bou_100 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → WeightedFiberEstimate 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def pol_101 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ _ => valuation_parameter_1 D S.wei_121 S.δ0 a ζ ≠ 0 ∧ ∀ d,
  valuation_parameter_1 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a ζ) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a ζ) ∧
  ∀ i, (∃ s, measure_regular_on D S.wei_121 S.δ0 (exi_103 a ζ (i, s))) → ∃ s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → WeightedFiberEstimate 2 w δ →
  ζ ^ 8 = -1 → Com_101 D a → ∀ q, Com_101 D (exi_103 a ζ q) ∧ (measure_regular_on D w δ (exi_103 a ζ q) →
    valuation_parameter_1 D w δ a ζ = distinguished_value_1 D w δ (exi_103 a ζ q) ∧ zpow_mul_mem_padic_int_iff D w δ a ζ = valuation_threshold D w δ (exi_103 a ζ q) ∧
    ∀ q', measure_regular_on D w δ (exi_103 a ζ q') → q'.1 = q.1)
def box_directional_max_first_coord_eq : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ X => derivation_scalar_integrality S a ζ X → ∀ d,
  eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ) (S.wei_121 2 * X)) = eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ) (S.wei_121 2 * X))
def box_directional_base_agreement : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ X => derivation_scalar_integrality S a ζ X → S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ →
  (∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ) →
  ¬ TranslatedFrame S a ∧ ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ
def pol_109 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, exists_valuation_adapted_coordinates D a ⊆ B → S.IndependentTriple B d →
  0 ≤ sum_109 (valuation_parameter_1 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ sum_109 (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ exists_valuation_adapted_coordinates D a, sum_109 (S.w d g) = 0
def pol_112 : Prop := box_parametrization_principle fun {K _} _ _ _ {D} S a ζ _ => quartic_coordinate_condition K a → ∀ d n, 0 ≤ n →
  S.directional_order_condition (valuation_monomial_lt_comparison D (S.δ d) a ζ) n d → 0 ≤ sum_109 (valuation_parameter_1 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ sum_109 (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ sum_109 (f670928 D (S.w d) a) ∧ ∀ q, sum_109 (e721402 (S.w d) (exi_103 a ζ q)) = 0 ∧ 0 ≤ sum_109 (o153732 D (S.w d) (exi_103 a ζ q)) ∧
    0 ≤ sum_109 (o097893 (S.w d) (exi_103 a ζ q))
def com_104 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → Com_101 D a →
  (∀ g ∈ valuation_monomial_lt_comparison D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => valuation_parameter_1 D v δ a ζ, fun v => zpow_mul_mem_padic_int_iff D v δ a ζ, fun v => f670928 D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ valuation_monomial_lt_comparison D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (measure_regular_on D w δ (exi_103 a ζ q) ↔ measure_regular_on D w' δ (exi_103 a ζ q)) ∧ (SquareCornerBounds w (exi_103 a ζ q) ↔ SquareCornerBounds w' (exi_103 a ζ q)) ∧
    ∀ f ∈ ({fun v => e721402 v (exi_103 a ζ q), fun v => scaled_from_cols_weight_le v (exi_103 a ζ q), fun v => o153732 D v (exi_103 a ζ q),
      fun v => o097893 v (exi_103 a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ bounded_multi_indices 20 (exists_finite_bihomogeneous_relations D δ a ζ), f w = w g ∧ f w' = w' g
def valuation_extension_condition_19 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → LatticeSpanningWitness D S.wei_121 S.δ0 a ζ X →
  ∀ d, LatticeSpanningWitness D (S.w d) (S.δ d) a ζ X
def box_flat_of_top_and_full : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  Full_1 D S.wei_121 S.δ0 (pro_100 ζ i a) X → Flat S (pro_100 ζ i a) X
def box_directional_vanishing_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  value_group_condition D S.wei_121 S.δ0 (pro_100 ζ i a) X → ¬ Full_1 D S.wei_121 S.δ0 (pro_100 ζ i a) X → ¬ TranslatedFrame S a ∧
  (∀ d, ¬ Full_1 D (S.w d) (S.δ d) (pro_100 ζ i a) X) ∧
  ((∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 ζ i a) * f670928 D (S.w d) a)) →
    ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 ζ i a) * f670928 D (S.w d) a) = 0)
def intermediate_valuation_hypothesis_3 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, derivation_embedding_entry D (S.w d) a ≤ derivation_embedding_entry D S.wei_121 a) → analytic_local_section_condition_1 S a (derivation_embedding_entry D S.wei_121 a)
def sub_100 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → analytic_local_section_condition_1 S a L →
  (SquareCornerBounds S.wei_121 a → S.wei_121 (generic_fiber_trdeg_formula D a) < X ∨ ∀ d, S.w d (generic_fiber_trdeg_formula D a) = X) ∧
  (X < S.wei_121 2 * L ^ 2 → scaled_from_cols_weight_le S.wei_121 a = 1 → SquareCornerBounds S.wei_121 a ∧ (TranslatedFrame S a → S.wei_121 (generic_fiber_trdeg_formula D a) < X ∧
    (∃ d, e721402 (S.w d) a < 1) ∧ ∃ d, e721402 (S.w d) (exi_116 a) < 1))
def monomial_parameter_condition : Prop := box_parametrization_principle fun S a _ X => ∀ L, Flat S a X → analytic_local_section_condition_1 S a L →
  Flat S (exi_116 a) X ∧ analytic_local_section_condition_1 S (exi_116 a) L
def valuative_field_condition_1 : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → analytic_local_section_condition_1 S a L → e721402 S.wei_121 a < 1 →
  ¬ SquareCornerBounds S.wei_121 a → SquareCornerBounds (S.w d0) a → X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2 ∧
  ((∃ d, admissible_direction S a d ∧ S.w d (generic_fiber_trdeg_formula D a) = X) ∨
    (∃ d d', d ≠ d' ∧ admissible_direction S a d ∧ admissible_direction S a d') ∧ ∀ d, sum_109 (o097893 (S.w d) a) = 0)
def polynomial_index_space : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → analytic_local_section_condition_1 S a L →
  X < S.wei_121 2 * L ^ 2 → scaled_from_cols_weight_le S.wei_121 a = 1 → BasedComparisonFamily S d1 → 0 < sum_109 (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → sum_109 (S.w d (a 1 / a 3)) = 0) → (∀ d, o153732 D (S.w d) a ≤ o153732 D S.wei_121 a) →
  o097893 S.wei_121 a ≤ S.wei_121 16 ∧ (sum_109 (o097893 (S.w d1) a) ≤ 2 * sum_109 (S.w d1 (a 1 / a 3)) ∨
    sum_109 (o097893 (S.w d2) a) ≤ 2 * sum_109 (S.w d1 (a 1 / a 3)))
def distance_configuration_condition : Prop := box_parametrization_principle fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.wei_121 (A ^ 8 - 1) = S.wei_121 8 → (∀ d, d ≠ d1 → 0 ≤ sum_109 (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ sum_109 (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ sum_109 (S.w d2 (A ^ 8 - 1)) → False
def quadruple_valuation_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := Place_1 K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def FieldValuedPoint : Prop := box_parametrization_principle fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → quadruple_valuation_condition D a u →
  valuation_operator_compatibility 2 K (valuation_monomial_lt_comparison D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ LatticeSpanningWitness D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, Full_1 D (S.w d) (S.δ d) (pro_100 ζ i a) X → X < S.w d 2 * derivation_embedding_entry D (S.w d) (pro_100 ζ i a) ^ 2

def universal_derivation_condition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → DirectionalValuationData 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)),
    z ^ 8 = -1 → Com_101 D a → quartic_coordinate_condition K a → exists_valuation_adapted_coordinates D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def exists_translated_frame_and_top_parameter : Prop := universal_derivation_condition fun {_ _} _ _ _ {D _} S a ζ => (∃ x, TranslatedFrame (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, valuation_parameter_1 D (S x).wei_121 (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def relation_action_and_interpolation_estimate : Prop := universal_derivation_condition fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, LatticeSpanningWitness D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (pro_100 ζ i a) X ∧ analytic_local_section_condition_1 (S x) (pro_100 ζ i a) L)
def GeneratedSublatticeEmbedding : Prop := universal_derivation_condition fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (pro_100 ζ i a) X ∧ analytic_local_section_condition_1 (S x) (pro_100 ζ i a) L) →
  ∀ x, (S x).wei_121 2 * L ^ 2 ≤ X
def wronskian_product_span_inclusion : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), RegularDerivation D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, exi_101 D a i j ≠ 0) →
  (∀ i j, i ≠ j → exi_101 D a i j ≠ 0) ∧ quartic_coordinate_condition K a ∧ ∀ u, Place_1 K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def valuation_extension_condition_4 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), IsCurveFunctionField k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), RegularDerivation D ∧ Place_1 k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def Local_1 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), RegularDerivation D → InvariantSpanningFamily 2 D → Com_101 D a → ¬ quadruple_valuation_condition D a u

def FermionicVacuumRelations (P : Prop) : Prop := Bou_100 → Choice → pol_101 → P
def valued_field_of_valuation_hypotheses : Prop := pol_101 → box_directional_max_first_coord_eq → box_directional_base_agreement → pol_109 → pol_112 → com_104 → exists_translated_frame_and_top_parameter
def polynomial_valuation_condition_15 : Prop := Choice → pol_101 → pol_109 → pol_112 → com_104 → exists_translated_frame_and_top_parameter → valuation_extension_condition_19 → box_flat_of_top_and_full →
  box_directional_vanishing_condition → intermediate_valuation_hypothesis_3 → relation_action_and_interpolation_estimate
def intermediate_field_valuation_condition_49 : Prop := Choice → pol_109 → pol_112 → com_104 → exists_translated_frame_and_top_parameter → sub_100 → monomial_parameter_condition → valuative_field_condition_1 → polynomial_index_space → distance_configuration_condition → GeneratedSublatticeEmbedding
def logarithmic_sum_bound : Prop := wronskian_product_span_inclusion → relation_action_and_interpolation_estimate → GeneratedSublatticeEmbedding → FieldValuedPoint → Local_1
def valuation_extension_criterion_2 : Prop := FixedPairDecomposition → is_admissible_scale_sequence → intermediate_field_continuity_1 → wronskian_product_span_inclusion → valuation_extension_condition_4 → Local_1 → finite_primitive_odd_diagonal_octic_solutions
def choice_of_bounded_algebraic_correspondence : Prop := Bou_100 → Choice
def polynomial_valuation_hypothesis_2 : Prop := Bou_100 → Choice → pol_101
def four_term_condition_of_octic_finiteness : Prop := finite_primitive_odd_diagonal_octic_solutions → four_term_equation_condition_3

theorem prime_ideal_reduction (e1 : FixedPairDecomposition) (e2 : is_admissible_scale_sequence) (spe_100 : intermediate_field_continuity_1) (r : Bou_100) (c : choice_of_bounded_algebraic_correspondence)
    (t : polynomial_valuation_hypothesis_2) (h1 : FermionicVacuumRelations box_directional_max_first_coord_eq) (h2 : FermionicVacuumRelations box_directional_base_agreement) (h3 : pol_109) (h4 : pol_112) (h5 : com_104)
    (abv_100 : FermionicVacuumRelations valuation_extension_condition_19) (h7 : FermionicVacuumRelations box_flat_of_top_and_full) (h_loc_9582 : FermionicVacuumRelations box_directional_vanishing_condition) (h_loc_102 : FermionicVacuumRelations intermediate_valuation_hypothesis_3) (hlo_156 : FermionicVacuumRelations sub_100)
    (h_lt_190 : monomial_parameter_condition) (h_loc_5274 : FermionicVacuumRelations valuative_field_condition_1) (h12 : FermionicVacuumRelations polynomial_index_space) (h13 : distance_configuration_condition) (h_le_3817 : FermionicVacuumRelations FieldValuedPoint) (g1 : valued_field_of_valuation_hypotheses) (g2 : polynomial_valuation_condition_15)
    (lift_compatibility_of_intertwining : intermediate_field_valuation_condition_49) (level_subgroup_of_matrix_and_polynomial : wronskian_product_span_inclusion) (polynomial_bound_of_joint_filtration : valuation_extension_condition_4) (determinant_bounds_of_local_subgroups : logarithmic_sum_bound) (continuous_polynomial_of_lie_reduction : valuation_extension_criterion_2) : finite_primitive_odd_diagonal_octic_solutions :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  continuous_polynomial_of_lie_reduction e1 e2 spe_100 level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration (determinant_bounds_of_local_subgroups level_subgroup_of_matrix_and_polynomial (g2 c t h3 h4 h5 e (abv_100 r c t) (h7 r c t) (h_loc_9582 r c t) (h_loc_102 r c t))
    (lift_compatibility_of_intertwining c h3 h4 h5 e (hlo_156 r c t) h_lt_190 (h_loc_5274 r c t) (h12 r c t) h13) (h_le_3817 r c t))

end w_arith.ExtValProp
