module
public import P.UniformSectionFrameBounds_M50242
public import P.UniformHeightConjecture_M60722
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height Neron_1 Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def eve_101 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def FlatGradedFrame (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = eve_101 τ fun j => M * n j

def conjugate_dual_list_criterion (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def derivation_coordinate_condition (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = eve_101 τ q ∧ ∀ l, eve_101 τ l ∈ Λ → ∃ n : ℤ, conjugate_dual_list_criterion l q = n

abbrev IterateUpperBound (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def is_etale_polynomial_presentation (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (IterateUpperBound g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = eve_101 τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra base_field ℂ]

def NonvanishingHolomorphicLift (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := Siegel_1 τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, embedded_coordinate_condition (algebraMap base_field ℂ) (the_102 M τ (eve_101 τ q)) y

def TranslatedFrame (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[base_field] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (the_102 M τ z c)) = κ • the_102 M τ w

variable {E : Type} [Field E] [Algebra base_field E]

def period_coordinate_condition (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : Der_100 g M → E) : Prop :=
  IntermediateField.adjoin base_field (Set.range x) = ⊤ ∧ x (standard_derivation_conditions hM) = 1 ∧
    ∀ (P : MvPolynomial (Der_100 g M) base_field) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ period_relation_ideal base_field (algebraMap base_field ℂ) τ M)

def BoundedPowerSeriesSum (τ : Matrix (Fin g) (Fin g) ℂ) (x : Der_100 g M → E) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ) : Prop :=
  embedded_coordinate_condition (ev : E →+* ℂ) (the_102 M τ z) x

structure ThetaTranslationLaw (τ : Matrix (Fin g) (Fin g) ℂ) (x : Der_100 g M → E) (Θ : AdditiveFieldAction E (IterateUpperBound g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, BoundedPowerSeriesSum τ x z ev →
    BoundedPowerSeriesSum τ x (z + eve_101 τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : is_etale_polynomial_presentation τ M (FlatGradedFrame τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, conjugate_dual_list_criterion (fun j => l j) (fun j => n j / M) = k

structure PeriodKernelBounds {K : Type} [Field K] (A : AbelianVariety_1 K) (a : K →+* base_field) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.poi_100 ((algebraMap base_field ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → FlatGradedFrame τ 1 z
  high : ∀ z, FlatGradedFrame τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  mat_109 : ∀ (σ : ℂ ≃ₐ[base_field] ℂ) h z, ∃ w, A.map_points (σ : ℂ →+* ℂ) h (u z) = u w ∧ TranslatedFrame τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def period_lattice_equivalence_condition (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, FlatGradedFrame W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ derivation_coordinate_condition τ Λ (z (true, j))

omit [Algebra base_field ℂ]

def theta_coordinate_height_bound (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : Der_100 g R → L), embedded_coordinate_condition i (theta_value_at_level R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def period_matrix_property (P : ∀ [Algebra base_field ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra base_field ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → NonvanishingHolomorphicLift τ → P g M hM τ

def universal_rank_condition (P : ∀ [Algebra base_field ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra base_field E], (Der_100 g M → E) → Prop) : Prop := period_matrix_property fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra base_field E] (x : Der_100 g M → E), period_coordinate_condition τ hM x → P g M hM τ E x

def fractional_ideal_condition_7 : Prop := ∀ [Algebra base_field ℂ] (E : Type) [Field E] [Algebra base_field E] [Countable E]
  (i : E →ₐ[base_field] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[base_field] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[base_field] ℂ, ∃ σ : ℂ ≃ₐ[base_field] ℂ, ∀ y, σ (i y) = i' y

def number_field_fractional_ideal_condition : Prop := period_matrix_property fun _ M _ τ => (∀ z, the_102 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, the_102 M τ z = κ • the_102 M τ w) ↔ FlatGradedFrame τ M (z - w)) ∧
  (∀ σ z, ∃ w, TranslatedFrame τ M σ z w) ∧ DenseRange (eve_101 τ) ∧ Function.Injective (eve_101 τ) ∧
  ∀ c, Differentiable ℂ (fun z => the_102 M τ z c) ∧ ∃ z, the_102 M τ z c ≠ 0

def translated_frame_preservation : Prop := period_matrix_property fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → NonvanishingHolomorphicLift τ' →
  (∀ z, (∀ j, FlatGradedFrame τ M (z j)) → FlatGradedFrame τ' M' (T z)) →
    ∀ σ z w, (∀ j, TranslatedFrame τ M σ (z j) (w j)) → TranslatedFrame τ' M' σ (T z) (T w)

def derivation_rank_realization : Prop := period_matrix_property fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra base_field E) (x : Der_100 g M → E), period_coordinate_condition τ hM x

def DifferentialCoordinateSystem : Prop := universal_rank_condition fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[base_field] ℂ, (∀ j, BoundedPowerSeriesSum τ x (z j) (ev j)) ∧
    independent_embedding_ranges (E := fun _ => E) ev

def ded_100 : Prop := universal_rank_condition fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
  (∀ eval_sum_eq_zero_map, BoundedPowerSeriesSum τ x z eval_sum_eq_zero_map → eval_sum_eq_zero_map = ev) ∧
  (∀ σ w, TranslatedFrame τ M σ z w ↔ BoundedPowerSeriesSum τ x w ((σ : ℂ →ₐ[base_field] ℂ).comp ev)) ∧
  (∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, TranslatedFrame τ M σ z z → σ a = a

def exists_shift_equiv_preserving_series_sum : Prop := universal_rank_condition fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[base_field] E,
  ∀ z ev, BoundedPowerSeriesSum τ x z ev → BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t : E →ₐ[base_field] E))

def characteristic_of_int_vector (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : Der_100 g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def theta_translation_law : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, the_102 M τ (z + eve_101 τ fun j => n' j / M) (characteristic_of_int_vector hM n) *
      the_102 M τ z (characteristic_of_int_vector hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        the_102 M τ z (characteristic_of_int_vector hM (n + n')) *
          the_102 M τ (z + eve_101 τ fun j => n' j / M) (standard_derivation_conditions hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = conjugate_dual_list_criterion (fun j => n j / M) (fun j => l j) + k

def ideal_norm_bound_3 : Prop := universal_rank_condition fun g M _ τ E _ _ x =>
  ∃ Θ : AdditiveFieldAction E (IterateUpperBound g M), ThetaTranslationLaw τ x Θ

def theta_structure_condition : Prop := universal_rank_condition fun g M _ τ E _ _ x =>
  ∀ Θ : AdditiveFieldAction E (IterateUpperBound g M), ThetaTranslationLaw τ x Θ → Θ.exists_relative_slope_measure_1

def nsmul_surjective_and_card_ker_1 : Prop := universal_rank_condition fun g M _ τ E _ _ x =>
  ∀ Θ : AdditiveFieldAction E (IterateUpperBound g M), ThetaTranslationLaw τ x Θ → ∃ ν : E →ₐ[base_field] E, ∀ a y, Θ.t a (ν y) = ν y

def theta_fixed_field_criterion : Prop := universal_rank_condition fun g M _ τ E _ _ x => ∀ (Θ : AdditiveFieldAction E (IterateUpperBound g M)) Λ G z
  (ev : E →ₐ[base_field] ℂ) (σ : ℂ ≃ₐ[base_field] ℂ) w, ThetaTranslationLaw τ x Θ → is_etale_polynomial_presentation τ M Λ G → BoundedPowerSeriesSum τ x z ev →
    TranslatedFrame τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def theta_lattice_bounds : Prop := universal_rank_condition fun g M _ τ E _ _ x => ∀ (Θ : AdditiveFieldAction E (IterateUpperBound g M))
  (Λ : AddSubgroup (Fin g → ℂ)), ThetaTranslationLaw τ x Θ → (∀ z ∈ Λ, FlatGradedFrame τ 1 z) → (∀ z, FlatGradedFrame τ M z → z ∈ Λ) →
    ∃ G G', Θ.subgroup_compatibility_1 G G' ∧ is_etale_polynomial_presentation τ M (· ∈ Λ) G ∧ is_etale_polynomial_presentation τ M (derivation_coordinate_condition τ Λ) G'

def embedding_stabilizer_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.coordinate_field_of_two_families ∧ ∀ P : A.poi_100 i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.coordinate_field_of_two_families →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.map_points σ h P = P ↔ σ.comp ψ = ψ

def fractional_ideal_condition_3 : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra base_field F] (a : L →+* base_field) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap base_field F).comp a → IntermediateField.adjoin base_field (Set.range ψ) = ⊤ → ProperFlatModel a ψ

def dedekind_ideal_condition_25 : Prop := universal_rank_condition fun g M _ τ E _ _ x => ∀ (Θ : AdditiveFieldAction E (IterateUpperBound g M)) (K : Type)
  [Field K] [NumberField K] (A : AbelianVariety_1 K) (a : K →+* base_field) (m : ℕ) u G (F : Type) [Field F] [Algebra base_field F]
  (j : F →ₐ[base_field] E), ThetaTranslationLaw τ x Θ → PeriodKernelBounds A a τ m u → m ∣ M → is_etale_polynomial_presentation τ M (· ∈ u.ker) G →
    Θ.subgroup_embedding_condition G j → ∃ ψ : A.coordinate_field_of_two_families →+* F, ProperFlatModel a ψ

def exceptional_polynomial_height_bound : Prop := universal_rank_condition fun g M _ τ E _ _ x => ∀ (Θ : AdditiveFieldAction E (IterateUpperBound g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (IterateUpperBound g M)) (F : J → IntermediateField base_field E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra base_field Ψ] (x' : Der_100 g' R → Ψ), ThetaTranslationLaw τ x Θ → (∀ j, is_etale_polynomial_presentation τ M (Λ j) (G j)) →
  (∀ j, Θ.subgroup_embedding_condition (G j) (F j).val) → Even R → NonvanishingHolomorphicLift W → period_coordinate_condition W hR x' →
  (∀ z, FlatGradedFrame W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[base_field] Ψ,
    independent_embedding_ranges (E := fun j => F j) i ∧ IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) = ⊤

def ideal_norm_bound : Prop := universal_rank_condition fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* base_field) (y : Der_100 g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (ψ : evaluation_field hM ρ →+* E),
    embedded_coordinate_condition ((algebraMap base_field ℂ).comp a) (theta_value_at_level M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    period_relation_ideal_base_change L ((algebraMap base_field ℂ).comp a) τ M ∧ period_evaluation_compatible L ((algebraMap base_field ℂ).comp a) τ M F ρ ∧
    ProperFlatModel a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (evaluation_coordinate hM ρ c) = x c

def field_point_condition_1 {F : Type} [Field F] [Algebra base_field F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  plane_parametrization_condition φ₀ x₀ ∧ lattice_matrix_condition φ₀ x₀ ∧ ∀ φ x, (plane_parametrization_condition φ x →
    ∃ c : base_field, gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * φ₀) x₀) ∧ ∀ c : base_field, Dua_100 base_field x → φ ≠ 0 →
      gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * φ₀) x₀ →
        ∀ σ : base_field →+* ℂ, archimedean_height σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ₀ x₀

def uniform_multiple_field_point_existence : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ universal_rank_condition fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), field_point_condition_1 φ₀ x₀

def field_point_condition_map : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] (a : E →ₐ[base_field] F)
  (j : F →ₐ[base_field] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), field_point_condition_1 φ₀ x₀ → field_point_condition_1 (a φ₀) (a ∘ x₀)

def regular_model_uniqueness : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  field_point_condition_1 φ₀ x₀ → ∃ m : AffineFunctionFieldModel L K g, m.Regular_1 ∧ ∀ m' : AffineFunctionFieldModel L K g,
    m'.Regular_1 ↔ ∃ a : L, m'.base_change_volume_form L K = algebraMap L K a • m.base_change_volume_form L K

def dedekind_uniform_bounds (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ base_field) [NumberField K] (A : AbelianVariety_1 K),
    ∃ (_ : Algebra base_field ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      NonvanishingHolomorphicLift τ ∧ NonvanishingHolomorphicLift W ∧ PeriodKernelBounds A (algebraMap K base_field) τ m u ∧ period_lattice_equivalence_condition τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) → theta_coordinate_height_bound W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def derivation_iterate_bound : Prop := ∀ [Algebra base_field ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety_1 K) (a : K →+* base_field) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  NonvanishingHolomorphicLift τ → NonvanishingHolomorphicLift W → PeriodKernelBounds A a τ m u → period_lattice_equivalence_condition τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra base_field F) (_ : Algebra base_field Ψ) (ψ : A.coordinate_field_of_two_families →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : Der_100 (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : base_field),
      ProperFlatModel a ψ ∧ field_point_condition_1 φ₀ x₀ ∧ period_coordinate_condition W hR x' ∧ plane_parametrization_condition φ₁ x₁ ∧ lattice_matrix_condition φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : AbsoluteValueExtensionPoint, s.v c * weighted_local_height s φ₁ x₁ ≤ weighted_local_height s φ₀ x₀ ^ 8) ∧
      ∀ σ : base_field →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ₁ x₁ ≤ archimedean_height σ φ₀ x₀ ^ 8

def projective_point_field_condition : Prop := ∀ (K : IntermediateField ℚ base_field) [NumberField K] (A : AbelianVariety_1 K),
  (A.dim = 0 → A.admits_siegel_period_matrix ∧ Function.Surjective (algebraMap K A.coordinate_field_of_two_families)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.local_reduction_condition_2 w

end w_arith.AbelianHeights_1.Dual
