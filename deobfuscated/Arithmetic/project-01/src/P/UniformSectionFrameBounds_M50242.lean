module
public import P.AbsoluteValueExtensionPoint_M82868

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module NumberField IsDedekindDomain Neron_1
open scoped NNReal ENNReal nonZeroDivisors

def archimedean_height {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : AffineFunctionFieldModel L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.archimedean_contribution σ

section
variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ}

def plane_parametrization_condition (φ : F) (x : Fin g → F) : Prop :=
  Dua_100 base_field x ∧ φ ≠ 0 ∧ ∀ σ : base_field →+* ℂ, 0 < archimedean_height σ φ x ∧ archimedean_height σ φ x < ⊤

def lattice_matrix_condition (φ : F) (x : Fin g → F) : Prop := ∃ (c : base_field) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, RegularOn_1 base_field (S : Set F) (gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * φ) x)
end

def ProperFlatModel {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra base_field F] (a : L →+* base_field)
    (ψ : K →+* F) : Prop := IsCompositum_1 a (algebraMap L K) (algebraMap base_field F) ψ

def AbsoluteValueExtensionPoint.UniformSectionFrameBounds (s : AbsoluteValueExtensionPoint) {L : Type} [Field L] [NumberField L] (a : L →+* base_field) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure AdditiveFieldAction (E H : Type) [Field E] [Algebra base_field E] [AddCommGroup H] where
  t : H → E ≃ₐ[base_field] E
  H₀ : AddSubgroup H
  r : H → E
  period_condition_add : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  exists_image_ne_zero : ∀ m, r m ≠ 0
  map_add_eq_smul_twisted_mul : ∀ m m', ∃ c : base_field, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap base_field E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace AdditiveFieldAction
variable {E H : Type} [Field E] [Algebra base_field E] [AddCommGroup H] (Θ : AdditiveFieldAction E H)

def subgroup_compatibility_1 (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def subgroup_embedding_condition (G : AddSubgroup H) {F : Type} [Field F] [Algebra base_field F] (j : F →ₐ[base_field] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def RelativeSlopeMeasure {Φ : Type} [Field Φ] [Algebra base_field Φ] (i₁ i₂ μ : E →ₐ[base_field] Φ) : Prop :=
  independent_embeddings i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[base_field] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def exists_relative_slope_measure_1 : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra base_field Φ) (i₁ i₂ μ : E →ₐ[base_field] Φ), Θ.RelativeSlopeMeasure i₁ i₂ μ
end AdditiveFieldAction

def additive_field_action_principle (P : ∀ (E H : Type) [Field E] [Algebra base_field E] [AddCommGroup H], AdditiveFieldAction E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra base_field E] [AddCommGroup H] [Finite H] (Θ : AdditiveFieldAction E H), P E H Θ

def field_embedding_principle (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F],
    (L →+* base_field) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra base_field F] (a : L →+* base_field) (ψ : K →+* F), ProperFlatModel a ψ → P L K F a ψ

def field_tuple_criterion (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)] (F : Type)
    [Field F] [Algebra base_field F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)] (F : Type) [Field F]
    [Algebra base_field F] (i : ∀ j, E j →ₐ[base_field] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    independent_embedding_ranges i → IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) = ⊤ → (∀ j, Dua_100 base_field (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def height_one_place_criterion {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : AffineFunctionFieldModel L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  Eventually_1 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K'), Q L' j w' c

def section_frame_dedekind_field_condition : Prop := additive_field_action_principle fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.subgroup_compatibility_1 G G') ∧ Θ.subgroup_compatibility_1 Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.subgroup_compatibility_1 G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' group_eq : AddSubgroup H) (l : ℕ), Θ.subgroup_compatibility_1 G₀ G₀' → Θ.subgroup_compatibility_1 G₁ group_eq → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → group_eq ≤ G₀' ∧ group_eq.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : base_field, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def section_frame_local_dedekind_condition : Prop := additive_field_action_principle fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField base_field E, Θ.subgroup_embedding_condition G F.val) ∧ forall_field_towers fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[base_field] E) (j' : F' →ₐ[base_field] E), G ≤ G' → Θ.subgroup_embedding_condition G j → Θ.subgroup_embedding_condition G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def unique_common_extension : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra base_field F₁] [Algebra base_field F₂]
  [Algebra base_field F] (i₁ : F₁ →ₐ[base_field] F) (i₂ : F₂ →ₐ[base_field] F), independent_embeddings i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[base_field] F₁) (σ₂ : F₂ ≃ₐ[base_field] F₂),
      ∃! τ : F ≃ₐ[base_field] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def fixed_field_compositum_condition : Prop := additive_field_action_principle fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ]
  (i₁ i₂ : E →ₐ[base_field] Φ) (G G' : AddSubgroup H) (y : Φ), independent_embeddings i₁ i₂ → (∀ (τ : Φ ≃ₐ[base_field] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin base_field (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def equivariant_embedding_condition : Prop := additive_field_action_principle fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ]
  (i₁ i₂ μ : E →ₐ[base_field] Φ) (G G' : AddSubgroup H), Θ.RelativeSlopeMeasure i₁ i₂ μ → Θ.subgroup_compatibility_1 G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[base_field] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def independent_embeddings_twist_condition : Prop := additive_field_action_principle fun E H _ _ _ Θ => Θ.exists_relative_slope_measure_1 → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra base_field F₁] [Algebra base_field F₂] (j₁ : F₁ →ₐ[base_field] E) (j₂ : F₂ →ₐ[base_field] E) (G₀ G₁ G₀' group_eq : AddSubgroup H)
  (a b : H) (ζ : base_field) (σ₁ : F₁ ≃ₐ[base_field] F₁) (σ₂ : F₂ ≃ₐ[base_field] F₂), Θ.subgroup_compatibility_1 G₀ G₀' → Θ.subgroup_compatibility_1 G₁ group_eq → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.subgroup_embedding_condition G₀ j₁ → Θ.subgroup_embedding_condition group_eq j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F) (i₁ : F₁ →ₐ[base_field] F) (i₂ : F₂ →ₐ[base_field] F) (σ τ : F ≃ₐ[base_field] F)
      (y : F), independent_embeddings i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap base_field F ζ * (σ y * τ y)

def dedekind_arithmetic_condition : Prop := additive_field_action_principle fun E H _ _ _ Θ => Θ.exists_relative_slope_measure_1 → forall_field_towers fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[base_field] E) (j' : F' →ₐ[base_field] E) (s : AbsoluteValueExtensionPoint) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.subgroup_compatibility_1 G G' → Θ.subgroup_embedding_condition G j → Θ.subgroup_embedding_condition G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * weighted_local_height s φ x ≤ weighted_local_height s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def additive_lattice_condition : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : AffineFunctionFieldModel L F g, Dua_100 L (fun j => (m.coord j : F)) ∧
    ∀ σ, archimedean_height σ (m.coeff : F) (fun j => (m.coord j : F)) = m.archimedean_contribution σ) ∧
  ∀ (φ : F) (x : Fin g → F), Dua_100 L x → φ ≠ 0 →
    (∃ m : AffineFunctionFieldModel L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → archimedean_height σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ x

def dual_tangent_base_change : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → Dua_100 base_field x → φ ≠ 0 → Dua_100 base_field (algebraMap E F ∘ x) ∧ ∀ σ : base_field →+* ℂ,
    archimedean_height σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * archimedean_height σ φ x

def number_field_point_condition : Prop := field_tuple_criterion fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => Dua_100 base_field y

def archimedean_height_product_formula : Prop := field_tuple_criterion fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : base_field →+* ℂ,
  (∀ j, archimedean_height σ (φ j) (x j) < ⊤) → archimedean_height σ ψ y = ∏ j, archimedean_height σ (φ j) (x j)

def integral_subgroup_condition : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (Dua_100 L x ↔ Dua_100 base_field (ψ ∘ x)) ∧ (Dua_100 L x → φ ≠ 0 → ∀ σ : base_field →+* ℂ,
    archimedean_height σ (ψ φ) (ψ ∘ x) = archimedean_height (σ.comp a) φ x)

def padic_subfield_polynomial_continuity : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] (i : E →ₐ[base_field] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : base_field), lattice_matrix_condition φ x →
    gram_form_eq_quadratic_of_sum base_field φ' x' = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * i φ) (i ∘ x) → lattice_matrix_condition φ' x') ∧
  field_tuple_criterion fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, lattice_matrix_condition (φ j) (x j)) → lattice_matrix_condition ψ y

def extends_number_field_embedding : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* base_field),
  (∀ w, ∃ s : AbsoluteValueExtensionPoint, s.UniformSectionFrameBounds a w) ∧ (∀ s : AbsoluteValueExtensionPoint, ∃ w, s.UniformSectionFrameBounds a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : base_field →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* base_field, a'.comp b = a

def proper_flat_model_field_range_extension : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset base_field), ∃ L₁ : IntermediateField ℚ base_field, FiniteDimensional ℚ L₁ ∧ (C : Set base_field) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* base_field), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, ProperFlatModel a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' Set.range a')

def valuation_realizes_local_ring : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : AbsoluteValueExtensionPoint) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.UniformSectionFrameBounds a w → AnalyticGroupCoordinatesAtOne w O T → Dua_100 L T →
    ∃ v : Valuation F ℝ≥0, LocallyScaledValuation s v ∧ IntegralDifferentialBasis v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def dedekind_localization_condition : Prop := field_embedding_principle fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), IntegralValuationFrame s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* base_field) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ ProperFlatModel a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.UniformSectionFrameBounds a' w' ∧ AnalyticGroupCoordinatesAtOne w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def ideal_factorization_condition_7 : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), Dua_100 L x → I ≠ 0 → (I : Set L) = smoothMultipliers_1 L (𝓞 L) (gram_form_eq_quadratic_of_sum L φ x) →
    ∀ s : AbsoluteValueExtensionPoint, ∃ c ∈ I, 1 ≤ s.v (a c) * weighted_local_height s (ψ φ) (ψ ∘ x)

def dedekind_domain_ideal_condition : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), height_one_place_criterion m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def valuation_power_bound_1 : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g) (s : AbsoluteValueExtensionPoint) w
  (n : ℕ) (d : L), s.UniformSectionFrameBounds a w → 1 < s.v (a d) * weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    height_one_place_criterion m fun L' _ _ j w' c =>
      @IsAbovePlace_1 L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def number_ring_extension_condition : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AffineFunctionFieldModel L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → affine_function_field_model_condition_1 m →
  (height_one_place_criterion m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    affine_model_height_bound m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.archimedean_contribution σ).toReal / 2) / finrank ℚ L)

def fractional_ideal_norm_bound : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → affine_function_field_model_condition_1 m →
  (∀ s : AbsoluteValueExtensionPoint, ∃ d ∈ J, 1 ≤ s.v (a d) * weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    affine_model_height_bound m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.archimedean_contribution σ).toReal / 2) / finrank ℚ L + 1)

def operator_matrix_transport_and_adjoint : Prop := field_embedding_principle fun K E _ _ _ _ _ _ _ a ψ => field_embedding_principle fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g') (c : base_field) (H : ℝ), 0 < r → c ≠ 0 → m.Regular_1 →
    m'.Regular_1 → affine_function_field_model_condition_1 m → (∀ s : AbsoluteValueExtensionPoint, s.v c * weighted_local_height s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : base_field →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.archimedean_contribution (σ.comp b) ≤ m.archimedean_contribution (σ.comp a) ^ r) →
      affine_model_height_bound m' H → affine_model_height_bound m (H / r + 1)

def has_class_group_bound : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g),
  lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) → affine_function_field_model_condition_1 m

end w_arith.AbelianHeights_1.Dual
