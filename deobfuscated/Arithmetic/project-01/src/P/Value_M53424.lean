module
public import P.LangSilvermanHeightBound_M21372
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open Neron_1 Dual intermediate_field_valuation_condition_39 NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev Ground_1 : Type := IntermediateField ℚ base_field

def polynomial_generation_over_subrings (c : base_field) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def ground_polynomial_condition (L : Ground_1) (P : MvPolynomial (Fin G) base_field) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev eval_nested_mv_polynomial (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) base_field →+* base_field := MvPolynomial.eval fun i => u₀ i

structure IntegralMonicRelation (L : Ground_1) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) base_field)
    (Φ : (MvPolynomial (Fin G) base_field)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  exists_int_of_linear_tests : ground_polynomial_condition L l ∧ ∀ i, ground_polynomial_condition L (Φ.coeff i)
  leading : polynomial_generation_over_subrings (eval_nested_mv_polynomial u₀ l) n
  simple : ∃ a b r, (∀ i, ground_polynomial_condition L (coeff a i) ∧ ground_polynomial_condition L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    polynomial_generation_over_subrings (eval_nested_mv_polynomial u₀ r) n

variable [Algebra base_field ℂ]

abbrev exists_valuation_adapted_coordinates (K : Ground_1) : K →+* ℂ := (algebraMap base_field ℂ).comp (algebraMap K base_field)

def preserves_edge_data (σ : ℂ ≃+* ℂ) (L : Ground_1) : Prop := ∀ c, σ (exists_valuation_adapted_coordinates L c) = exists_valuation_adapted_coordinates L c

def bounded_algebraic_relation_1 {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin base_field (Set.range t)) y

def is_gauss_valuation_on_family (s : AbsoluteValueExtensionPoint) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J base_field, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def value_1 {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation base_field ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure IntegralSeparabilityWitness (L : Ground_1) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → base_field) : Prop where
  exists_int_of_linear_tests : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬preserves_edge_data σ L → ∑ j, σ (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def paired_label_condition (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def is_adapted_family (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def exists_addition_and_square_product_formulas [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → base_field) (T : ι × ι → ι × ι → base_field),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def pol_104 (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ base_field) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def tangent_minor_cross_identity (b : W) (i : ι) : ℂ := p b i / p b (f none)

def exists_embedding_transcendental_image (b : W) (i : Fin G) : ℂ := tangent_minor_cross_identity p f b (f (some i))

def arithmetic_system_condition (L : Ground_1) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) base_field)
    (Φ : ι → (MvPolynomial (Fin G) base_field)[X]) : Prop := ∀ i, IntegralMonicRelation L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (exists_embedding_transcendental_image p f b)).toRingHom (MvPolynomial.aeval (exists_embedding_transcendental_image p f b) (l i) * tangent_minor_cross_identity p f b i) = 0
end

variable {K : Ground_1} (A : AbelianVariety_1 K)

variable {A} in
def rational_functions_take_values (σ : ℂ ≃+* ℂ) (P P' : A.poi_100 (exists_valuation_adapted_coordinates K)) : Prop := ∃ h, A.map_points (σ : ℂ →+* ℂ) h P = P'

structure SeparatingFormFamily (L : Ground_1) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.poi_100 (exists_valuation_adapted_coordinates K)
  up : A.poi_100 (exists_valuation_adapted_coordinates K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  prime_cast_ne_zero : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  geometric_compatibility : ∀ σ, preserves_edge_data σ L → ∀ b, ∃ b', paired_label_condition p σ b b'
  geometric_map_condition : ∀ σ, preserves_edge_data σ L → ∀ b b' c c', paired_label_condition p σ b b' → paired_label_condition p σ c c' → paired_label_condition p σ (b - c) (b' - c')
  differential_action_condition : ∀ σ, preserves_edge_data σ L → ∀ b b', paired_label_condition p σ b b' → rational_functions_take_values σ (down b) (down b')
  differential_map_condition_1 : ∀ σ, preserves_edge_data σ L → ∀ a a', rational_functions_take_values σ a a' → paired_label_condition p σ (up a) (up a')
  integral_matrix_property_3 : exists_addition_and_square_product_formulas p n
  dependent : pol_104 p G
  equations : ∃ u₀ l Φ, arithmetic_system_condition p f L δ n u₀ l Φ
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent base_field (exists_embedding_transcendental_image p f b) ∧ point_character_compatible (down b) χ

def coordinate_field_element_tuple_condition (φ : A.coordinate_field_of_two_families) (x : Fin g → A.coordinate_field_of_two_families) : Prop :=
  (∀ (P : A.poi_100 (exists_valuation_adapted_coordinates K)) χ, point_character_compatible P χ →
    ∃ χ', point_character_compatible (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin base_field (Set.range χ)) ∧
  ∀ (P R : A.poi_100 (exists_valuation_adapted_coordinates K)) χ χ' (B : IntermediateField base_field ℂ), point_character_compatible P χ → point_character_compatible R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, point_character_compatible (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin base_field (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation base_field ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → value_1 φ x ζ D = value_1 φ x χ D ∨ value_1 φ x ζ D = -value_1 φ x χ D

omit [Algebra base_field ℂ]

def binary_growth_bound_condition (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.local_reduction_condition_2 w) → A.dim ≠ 0 →
    ∃ (_ : Algebra base_field ℂ) (L : Ground_1) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (SeparatingFormFamily A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end w_arith.AbelianHeights_1.RelativeForm_1
