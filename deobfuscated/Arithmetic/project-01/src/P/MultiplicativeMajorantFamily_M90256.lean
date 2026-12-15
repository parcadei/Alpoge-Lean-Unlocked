module
public import P.IndependentTriple_M45195
public import P.SmoothModelCondition_M85181

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Neron_1 Dual Matrix
open scoped NNReal ENNReal

def point_character_compatible {K Ω : Type} [Field K] [Field Ω] {A : AbelianVariety_1 K} {i : K →+* Ω} (P : A.poi_100 i)
    (χ : A.coordinate_field_of_two_families →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def coordinate_endomorphism_condition {K : Type} [Field K] (A : AbelianVariety_1 K) (n : ℕ) (φ : A.coordinate_field_of_two_families →ₐ[K] A.coordinate_field_of_two_families) : Prop :=
  ∃ P : A.poi_100 (algebraMap K A.coordinate_field_of_two_families), point_character_compatible P (RingHom.id _) ∧ point_character_compatible (n • P) (φ : _ →+* _)

def coordinate_field_hom_condition {K F : Type} [Field K] [Field F] [Algebra base_field F] (A : AbelianVariety_1 K) (a : K →+* base_field)
    (ψ : A.coordinate_field_of_two_families →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra base_field Φ) (i₁ i₂ μ : F →ₐ[base_field] Φ)
    (P Q : A.poi_100 ((algebraMap base_field Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), independent_embeddings i₁ i₂ ∧ compatible_field_embeddings μ i₂ ∧
    point_character_compatible P ((i₁ : F →+* Φ).comp ψ) ∧ point_character_compatible Q ((i₂ : F →+* Φ).comp ψ) ∧
    point_character_compatible (P + Q) ((μ : F →+* Φ).comp ψ) ∧ field_point_condition_1 φ x) ∧
  ∃ (ι : F →ₐ[base_field] F) (P : A.poi_100 ((algebraMap base_field F).comp a)), point_character_compatible P ψ ∧
    point_character_compatible (-P) ((ι : F →+* F).comp ψ)

def FieldPointFunctor.field_point_compatibility_1 {K F : Type} [Field K] [Field F] [Algebra base_field F] (G : FieldPointFunctor F) (A : AbelianVariety_1 K)
    (ψ : A.coordinate_field_of_two_families →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[base_field] F), coordinate_endomorphism_condition A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id base_field F)

structure AbelianUniformizationData_2 [Algebra base_field ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra base_field E] [Algebra base_field F]
    {g M : ℕ} {A : AbelianVariety_1 K} {a : K →+* base_field} (u : (Fin g → ℂ) →+ A.poi_100 ((algebraMap base_field ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : Der_100 g M → E) (ψ : A.coordinate_field_of_two_families →+* F) (j : F →ₐ[base_field] E) :
    Prop where
  closure : ProperFlatModel a ψ
  back : Nonempty (E →ₐ[base_field] F)
  point : ∀ z ev, BoundedPowerSeriesSum τ x z ev → point_character_compatible (u z) (((ev.comp j : F →ₐ[base_field] ℂ) : F →+* ℂ).comp ψ)

def ResidueMetricCompatibility : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : AbelianVariety_1 K) (i : K →+* Ω),
  (∀ χ : A.coordinate_field_of_two_families →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.poi_100 i, point_character_compatible P χ) ∧
  (∀ (P : A.poi_100 i) χ, point_character_compatible P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', point_character_compatible P χ' → χ' = χ) ∧
  (∀ P : A.poi_100 i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, point_character_compatible P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.map_points l h) ∧
    ∀ (P : A.poi_100 i) χ, point_character_compatible P χ → point_character_compatible (A.map_points l h P) (l.comp χ)

def dedekind_model_condition_2 : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def valuation_ring_realization : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K) (𝒩 : SmoothSeparatedModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.coordinate_field_of_two_families, 𝒩.localRing_1 z = O ∧
    IsSmoothPlace_1 K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def exists_smooth_place_preserved_by_endomorphism : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K) (𝒩 : SmoothSeparatedModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → smooth_model_condition_1 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.coordinate_field_of_two_families)
    (m : ℕ) (φ : A.coordinate_field_of_two_families →ₐ[K] A.coordinate_field_of_two_families), 0 < m ∧ 𝒩.localRing_1 z = O ∧ IsSmoothPlace_1 K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ coordinate_endomorphism_condition A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def PadicClosureEmbedding : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : AbsoluteValueExtensionPoint) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.UniformSectionFrameBounds a w → AnalyticGroupCoordinatesAtOne w O T → Dua_100 L T →
    (∀ c, v (algebraMap base_field F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → LocallyScaledValuation s v ∧ IntegralDifferentialBasis v (ψ ∘ T)

def scaled_valuation_realizing_subalgebra : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : AbsoluteValueExtensionPoint) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.UniformSectionFrameBounds a w → AnalyticGroupCoordinatesAtOne w O T → Dua_100 L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[base_field] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ map_of_equiv_add_smul v (ν ^ j) = v ∧
      LocallyScaledValuation s v ∧ IntegralDifferentialBasis v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def tag_angle_condition : Prop := universal_rank_condition fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety_1 K) (a : K →+* base_field) (m : ℕ) u, PeriodKernelBounds A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F) (ψ : A.coordinate_field_of_two_families →+* F) (j : F →ₐ[base_field] E),
      AbelianUniformizationData_2 (g := g) u τ x ψ j

def is_dedekind_order_2 : Prop := ∀ [Algebra base_field ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), NonvanishingHolomorphicLift τ →
  NonvanishingHolomorphicLift (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def independent_embeddings_with_field_point : Prop := universal_rank_condition fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra base_field Φ)
  (i₁ i₂ : E →ₐ[base_field] Φ) (φ : Φ) (x : Fin (g + g) → Φ), independent_embeddings i₁ i₂ ∧ field_point_condition_1 φ x

def arithmetic_lattice_condition : Prop := universal_rank_condition fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra base_field F] (A : AbelianVariety_1 K) (a : K →+* base_field) u (ψ : A.coordinate_field_of_two_families →+* F) (j : F →ₐ[base_field] E), 0 < g →
    AbelianUniformizationData_2 (a := a) u τ x ψ j → coordinate_field_hom_condition A a ψ g

def compatible_field_point_functor_of_flat_model : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra base_field F] (A : AbelianVariety_1 K) (a : K →+* base_field)
  (ψ : A.coordinate_field_of_two_families →+* F) (g : ℕ), ProperFlatModel a ψ → coordinate_field_hom_condition A a ψ g → ∃ G : FieldPointFunctor F, G.field_point_compatibility_1 A ψ

def fraction_generator_specialization_condition : Prop := field_family_relation_condition fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra base_field Φ]
  (i₁ i₂ : F →ₐ[base_field] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), plane_parametrization_condition φ x → independent_embeddings i₁ i₂ → field_point_condition_1 φ' x' →
    G.field_point_condition φ x

def affine_model_criterion (P : ∀ (K : IntermediateField ℚ base_field) [NumberField K] (A : AbelianVariety_1 K),
    AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ base_field) [NumberField K] (A : AbelianVariety_1 K) m, m.Regular_1 → P K A m

def CompatibleThresholdExtension : Prop := affine_model_criterion fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F)
  (ψ : A.coordinate_field_of_two_families →+* F) (G : FieldPointFunctor F), ProperFlatModel (algebraMap K base_field) ψ ∧
    lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.field_point_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.field_point_compatibility_1 A ψ

def number_field_ideal_condition_23 : Prop := ∀ (F : Type) [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t → RegularOn_1 base_field {y | v y ≤ 1} (gram_form_eq_quadratic_of_sum base_field φ x) → t ≤ 1) ∧
  (lattice_matrix_condition φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : AbsoluteValueExtensionPoint, s'.v n * weighted_local_height s' φ x ≤ 1)

def MultiplicativeMajorantFamily {K F : Type} [Field K] [Field F] [Algebra base_field F] {g : ℕ} (a : K →+* base_field) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : AbsoluteValueExtensionPoint, s.v (a c) * weighted_local_height s φ x ≤ 1

def affine_model_field_realization : Prop := affine_model_criterion fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F)
  (ψ : A.coordinate_field_of_two_families →+* F), ProperFlatModel (algebraMap K base_field) ψ ∧ lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : SmoothSeparatedModel A (𝓞 K), smooth_model_condition_1 𝒩 ∨ IsProper 𝒩.hom → MultiplicativeMajorantFamily (algebraMap K base_field)
      (𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families)) (ψ m.coeff) fun j => ψ (m.coord j)

def exists_nonzero_smooth_multiplier : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g),
  lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K), c ≠ 0

def affine_model_ideal_condition : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → MultiplicativeMajorantFamily a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → affine_model_height_bound m H →
    model_height_condition m (𝔞 : Set L) H

def affine_model_height_bound_of_coeff_control : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)
  (𝔞 : Set L) (H : ℝ), affine_function_field_model_condition_1 m → (∃ c ∈ smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K), c ≠ 0) →
    smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K) ⊆ 𝔞 → model_height_condition m 𝔞 H → affine_model_height_bound m H

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
