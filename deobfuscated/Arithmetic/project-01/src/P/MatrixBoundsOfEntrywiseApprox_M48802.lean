module
public import P.Value_M53424

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open Neron_1 Dual intermediate_field_valuation_condition_39 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def dedekind_arithmetic_condition_2 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def exists_complex_valuation_extension_1 : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def number_field_ideal_principle : Prop := ∀ [Algebra base_field ℂ] (s : AbsoluteValueExtensionPoint) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), is_gauss_valuation_on_family s w T) ∧
  ∀ (w : _) (T : J → ℂ), is_gauss_valuation_on_family s w T → AlgebraicIndependent base_field T ∧ (∀ c, w (algebraMap base_field ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, bounded_algebraic_relation_1 T y → ∃ c, w y = s.v c

def arithmetic_dedekind_polynomial_condition : Prop := ∀ [Algebra base_field ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField base_field ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation base_field ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation base_field ℂ ℂ) y,
  bounded_algebraic_relation_1 t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField base_field ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def WittPolynomialWitness_1 : Prop := ∀ [Algebra base_field ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField base_field ℂ), AlgebraicIndependent base_field (Sum.elim u t) →
  ((∀ y ∈ B, bounded_algebraic_relation_1 u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent base_field x →
    (∀ j, bounded_algebraic_relation_1 t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent base_field z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def valuation_subfield_element_condition {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def extension_valuation_test (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def absolute_value_comparison_1 : Prop := extension_valuation_test fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def valuation_subfield_of_inertia_fixed : Prop := extension_valuation_test fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → valuation_subfield_element_condition w (algebraMap E N).fieldRange y

def dedekind_extension_condition_2 : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ valuation_subfield_element_condition w E y

def complex_coordinate_valuation_test (P : ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), is_gauss_valuation_on_family s w T → E = Subfield.closure (Set.range (exists_valuation_adapted_coordinates K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ valuation_subfield_element_condition w E y) → P K J w T M

def matrix_bound_dedekind_ideal_condition : Prop := complex_coordinate_valuation_test fun _ _ _ w T M => ∀ (D : Derivation base_field ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def valuation_family_criterion (P : ∀ (K : Ground_1) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := complex_coordinate_valuation_test fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), Dua_100 K x → ζ.comp (algebraMap K F) = exists_valuation_adapted_coordinates K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def valuation_range_and_basis_condition : Prop := valuation_family_criterion fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, Dua_100 K T ∧ IntegralValuationPresentation (v.comap (algebraMap K F)) v T

def dedekind_number_field_condition_12 : Prop := valuation_family_criterion fun K _ F _ _ g v => ∃ T : Fin g → F, Dua_100 K T ∧
  IntegralValuationPresentation (v.comap (algebraMap K F)) v T ∧ ∀ y, valuation_subfield_element_condition v (adjoin K (Set.range T)).toSubfield y

def exists_smooth_place_in_valuation_ring : Prop := valuation_family_criterion fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, IsSmoothPlace_1 K O ∧
  ∀ y ∈ O, v y ≤ 1

def ded_100 : Prop := ∀ [Algebra base_field ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation base_field ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L φ' x' → value_1 φ x χ D = value_1 φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → RegularOn_1 L O (gram_form_eq_quadratic_of_sum L φ x) →
      w (value_1 φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation base_field ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (value_1 φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (value_1 φ x χ (E ∘ I))

def number_field_local_condition_1 : Prop := ∀ [Algebra base_field ℂ], field_embedding_principle fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap base_field ℂ).comp a → ∃ b : F →ₐ[base_field] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin base_field (Set.range χ)

def orbit_label_condition : Prop := affine_model_criterion fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F)
  (ψ : A.coordinate_field_of_two_families →+* F), ProperFlatModel (algebraMap K base_field) ψ ∧ lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra base_field ℂ], coordinate_field_element_tuple_condition A m.coeff fun j => m.coord j

def dedekind_integrality_condition_1 : Prop := ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (g : ℕ) φ
  (x : Fin g → A.coordinate_field_of_two_families) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.poi_100 (exists_valuation_adapted_coordinates K)) (χ : Option R → A.coordinate_field_of_two_families →+* ℂ), Dua_100 K x → coordinate_field_element_tuple_condition A φ x →
  AlgebraicIndependent base_field (Function.uncurry t) → (∀ r, point_character_compatible (P r) (χ r) ∧ ∀ y, bounded_algebraic_relation_1 (t r) (χ r y)) →
    ∃ ζ, point_character_compatible (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation base_field ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      value_1 φ x ζ D = value_1 φ x (χ none) D ∨ value_1 φ x ζ D = -value_1 φ x (χ none) D

def matrix_approximation_dedekind_hypothesis : Prop := ∀ [Algebra base_field ℂ] (L : Ground_1) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → base_field), IntegralSeparabilityWitness L (discr L).natAbs θ θ'

def number_ring_condition_4 : Prop := ∀ [Algebra base_field ℂ] (L : Ground_1) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) base_field) (Φ : ι → _), n ≠ 0 → (∀ i, IntegralMonicRelation L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : Ground_1) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → base_field), L ≤ L' ∧
      (∀ i α, ((Φ i).map (eval_nested_mv_polynomial u₀)).IsRoot α → α ∈ L') ∧
      IntegralSeparabilityWitness L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def GaloisThetaForms : Prop := ∀ [Algebra base_field ℂ] (L : Ground_1) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → base_field) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), IntegralSeparabilityWitness L m θ θ' → AlgebraicIndependent base_field T →
  (∀ r r', preserves_edge_data ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent base_field fun a : R × I => ∑ j, τ a.1 (algebraMap base_field ℂ (θ j)) * T (a.2, j)

def dedekind_factorization_condition_1 : Prop := ∀ [Algebra base_field ℂ] (L L' : Ground_1) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → base_field) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), IntegralMonicRelation L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (eval_nested_mv_polynomial u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → is_gauss_valuation_on_family s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, exists_valuation_adapted_coordinates L' c ∈ N) →
      preserves_edge_data τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def invariant_family_principle_1 (P : ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (L : Ground_1) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), SeparatingFormFamily A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (L : Ground_1) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : SeparatingFormFamily A L W ι G δ n), P K A L W ι G δ n 𝒞

def exists_compatible_character_at_point : Prop := invariant_family_principle_1 fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, exists_valuation_adapted_coordinates L c ∈ B) → (∀ b χ, point_character_compatible (𝒞.down b) χ → is_adapted_family 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, point_character_compatible a χ → (∀ y, χ y ∈ B) → is_adapted_family 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, is_adapted_family 𝒞.p B b → is_adapted_family 𝒞.p B c → is_adapted_family 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent base_field u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ exists_embedding_transcendental_image 𝒞.p 𝒞.f b = u ∧ point_character_compatible (𝒞.down b) χ

def dedekind_place_condition_2 : Prop := ∀ [Algebra base_field ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), pol_104 p G →
  ∀ z : Option (Fin G) → adjoin base_field (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent base_field z

def dedekind_lattice_condition_2 : Prop := ∀ [Algebra base_field ℂ], universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField base_field ℂ) (w : Valuation ℂ ℝ≥0), IntegralValuationFrame s v T → Countable B →
  (∀ c, w (algebraMap base_field ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[base_field] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def dedekind_field_condition_5 : Prop := ∀ [Algebra base_field ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation base_field ℂ ℂ), exists_addition_and_square_product_formulas p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def invariant_family_principle (P : ∀ [Algebra base_field ℂ] (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (L : Ground_1) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), SeparatingFormFamily A L W ι G δ n → A.coordinate_field_of_two_families →
      (Fin g → A.coordinate_field_of_two_families) → AbsoluteValueExtensionPoint → ℝ≥0∞ → Prop) : Prop := invariant_family_principle_1 fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.coordinate_field_of_two_families) (F : Type) [Field F] [Algebra base_field F] (ψ : A.coordinate_field_of_two_families →+* F) s,
    ProperFlatModel (algebraMap K base_field) ψ → Dua_100 K x → coordinate_field_element_tuple_condition A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (weighted_local_height s (ψ φ) (ψ ∘ x))

def Tangent_1 : Prop := invariant_family_principle fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation base_field ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent base_field (exists_embedding_transcendental_image 𝒞.p 𝒞.f b) →
  point_character_compatible (𝒞.down b) χ → (∀ c, w (algebraMap base_field ℂ c) = s.v c) →
  (∀ y, bounded_algebraic_relation_1 (exists_embedding_transcendental_image 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (exists_embedding_transcendental_image 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (value_1 φ x χ (E ∘ I)) : ℝ≥0)

def polynomial_relation_condition_1 : Prop := invariant_family_principle fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ smoothMultipliers_1 K (𝓞 K) (gram_form_eq_quadratic_of_sum K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def dedekind_domain_condition_2 : Prop := affine_model_criterion fun K _ A m => A.dim = 0 → ∃ ψ : A.coordinate_field_of_two_families →+* base_field,
  ProperFlatModel (algebraMap K base_field) ψ ∧ lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ MultiplicativeMajorantFamily (algebraMap K base_field)
    (smoothMultipliers_1 K (𝓞 K) (m.base_change_volume_form K A.coordinate_field_of_two_families)) (ψ m.coeff) fun j => ψ (m.coord j)

def dedekind_extension_condition_10 : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K),
    ∀ s : AbsoluteValueExtensionPoint, s.v (n * a c) * weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → affine_model_height_bound m H →
      H + Real.log n ≤ H' → model_height_condition m (smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K)) H'

def matrix_bound_dedekind_number_field_condition : Prop := ∀ c, binary_growth_bound_condition c → polynomial_expansion_bound fun g d => g * ((c g d + 7) * c g d)

structure WittHomogeneityHypotheses : Prop extends WittCoordinateRelations where
  intermediate_field_integral_condition : independent_triple_valuation_condition
  valuation_measure_criterion_1 : valuation_extension_hypothesis_4
  valuation_field_algebra_1 : valuation_model_condition
  finite_valuation_data : ResidueMetricCompatibility
  between : tag_angle_condition
  arithmetic_lattice_condition_holds : arithmetic_lattice_condition
  intermediate_field_valuation_spec : fraction_generator_specialization_condition
  valuation_number_field : exists_nonzero_smooth_multiplier
  valuation_dedekind : affine_model_ideal_condition
  smooth_local_coordinates_exist : exists_smooth_local_coordinates
  exists_scalar_transform_of_homogeneous : ComplexPeriodPresentation
  dedekind_uniform_bounds_ackermann : ∃ R C, dedekind_uniform_bounds R C

structure ModelLiftingPrinciples : Prop where
  uniform_points_dedekind_property : dedekind_arithmetic_condition_2
  valuation_of_minpoly : WittHomogeneityHypotheses → exists_complex_valuation_extension_1
  integral_of_valuation : WittHomogeneityHypotheses → exists_complex_valuation_extension_1 → number_field_ideal_principle
  prime_absolute_value_condition_1 : arithmetic_dedekind_polynomial_condition
  exchange : WittPolynomialWitness_1
  decomposition : absolute_value_comparison_1
  inertia : absolute_value_comparison_1 → valuation_subfield_of_inertia_fixed
  prime_stabilizer : dedekind_arithmetic_condition_2 → valuation_subfield_of_inertia_fixed → dedekind_extension_condition_2
  dedekind_of_integral : WittHomogeneityHypotheses → number_field_ideal_principle → matrix_bound_dedekind_ideal_condition
  finite_indices_of_integral : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition
  refine_finite_indices : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition → dedekind_number_field_condition_12
  dedekind_of_finite_indices : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition → dedekind_number_field_condition_12 → exists_smooth_place_in_valuation_ring
  dual_integrality_2 : ded_100
  extend_rational_coordinates : WittHomogeneityHypotheses → number_field_local_condition_1
  invariant : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → ded_100 → number_field_local_condition_1 → orbit_label_condition
  finite_data_of_polynomials : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → WittPolynomialWitness_1 → dedekind_integrality_condition_1
  number_field_finiteness_5 : matrix_approximation_dedekind_hypothesis
  polynomial_of_number_field_finiteness : matrix_approximation_dedekind_hypothesis → number_ring_condition_4
  galois_data_2 : GaloisThetaForms
  integral_polynomial_of_integral : number_field_ideal_principle → dedekind_factorization_condition_1
  finite_algebra_of_dedekind : WittHomogeneityHypotheses → dedekind_arithmetic_condition_2 → exists_compatible_character_at_point
  finite_algebra_hypothesis : dedekind_place_condition_2
  mapped_polynomial_witt_lift : WittHomogeneityHypotheses → exists_complex_valuation_extension_1 → dedekind_lattice_condition_2
  finite_valuation_condition_37 : dedekind_field_condition_5
  tangent : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → WittPolynomialWitness_1 → ded_100 → exists_compatible_character_at_point → dedekind_place_condition_2 → dedekind_lattice_condition_2 → dedekind_field_condition_5 →
    Tangent_1
  exists_supported_symplectic_reduction : WittHomogeneityHypotheses → number_field_ideal_principle → arithmetic_dedekind_polynomial_condition → dedekind_extension_condition_2 → matrix_bound_dedekind_ideal_condition → exists_smooth_place_in_valuation_ring → ded_100 → dedekind_integrality_condition_1 →
    number_ring_condition_4 → GaloisThetaForms → dedekind_factorization_condition_1 → exists_compatible_character_at_point → Tangent_1 → polynomial_relation_condition_1
  logarithmic_error_term : WittHomogeneityHypotheses → number_field_ideal_principle → exists_smooth_place_in_valuation_ring → dedekind_domain_condition_2
  prime_field_constant : WittHomogeneityHypotheses → dedekind_extension_condition_10
  dedekind_of_minpoly_and_log_bound : WittHomogeneityHypotheses → orbit_label_condition → polynomial_relation_condition_1 → dedekind_domain_condition_2 → dedekind_extension_condition_10 → matrix_bound_dedekind_number_field_condition

theorem ModelLiftingPrinciples.mab_100 (S : ModelLiftingPrinciples) (k : WittHomogeneityHypotheses) : matrix_bound_dedekind_number_field_condition :=
  have extend : exists_complex_valuation_extension_1 := S.valuation_of_minpoly k
  have pow_dvd_of_mem_sup_span : number_field_ideal_principle := S.integral_of_valuation k extend
  have basis : valuation_range_and_basis_condition := S.finite_indices_of_integral k pow_dvd_of_mem_sup_span
  have smooth : exists_smooth_place_in_valuation_ring := S.dedekind_of_finite_indices k pow_dvd_of_mem_sup_span basis (S.refine_finite_indices k pow_dvd_of_mem_sup_span basis)
  have fields : exists_compatible_character_at_point := S.finite_algebra_of_dedekind k S.uniform_points_dedekind_property
  S.dedekind_of_minpoly_and_log_bound k (S.invariant k S.prime_absolute_value_condition_1 S.dual_integrality_2 (S.extend_rational_coordinates k))
    (S.exists_supported_symplectic_reduction k pow_dvd_of_mem_sup_span S.prime_absolute_value_condition_1 (S.prime_stabilizer S.uniform_points_dedekind_property (S.inertia S.decomposition))
      (S.dedekind_of_integral k pow_dvd_of_mem_sup_span) smooth S.dual_integrality_2 (S.finite_data_of_polynomials k S.prime_absolute_value_condition_1 S.exchange)
      (S.polynomial_of_number_field_finiteness S.number_field_finiteness_5) S.galois_data_2 (S.integral_polynomial_of_integral pow_dvd_of_mem_sup_span) fields
      (S.tangent k S.prime_absolute_value_condition_1 S.exchange S.dual_integrality_2 fields S.finite_algebra_hypothesis (S.mapped_polynomial_witt_lift k extend) S.finite_valuation_condition_37))
    (S.logarithmic_error_term k pow_dvd_of_mem_sup_span smooth) (S.prime_field_constant k)

end w_arith.AbelianHeights_1.RelativeForm_1
