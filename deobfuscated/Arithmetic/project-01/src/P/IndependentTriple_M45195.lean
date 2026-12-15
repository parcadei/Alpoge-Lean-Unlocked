module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω] {g : ℕ}

abbrev map_of_equiv_add_smul (w : Valuation Ω ℝ≥0) (a : F →ₐ[base_field] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def compatible_field_embeddings (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent base_field x → LinearIndependent E (a ∘ x)

def valuation_compatible (s : AbsoluteValueExtensionPoint) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap base_field Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def valued_embedding_condition (b : E →ₐ[base_field] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  IntegralValuationPresentation (map_of_equiv_add_smul w b) w t

def IndependentTriple (s : AbsoluteValueExtensionPoint) (w : Valuation Ω ℝ≥0) (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → base_field, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def valuation_extension_compatible_1 (s : AbsoluteValueExtensionPoint) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, IntegralValuationFrame s v T

def laurent_series_embedding_condition (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def PrimePowerFiberScaling (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (K : Subfield F) (π : base_field) : Prop :=
  algebraMap base_field F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def compatible_with_subfield (s : AbsoluteValueExtensionPoint) (L : Subfield base_field) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure FieldPointFunctor (F : Type) [Field F] [Algebra base_field F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'], (Ω →ₐ[base_field] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω], (F →ₐ[base_field] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (a b : F →ₐ[base_field] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω')
    (a : F →ₐ[base_field] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (a b : F →ₐ[base_field] Ω), compatible_field_embeddings a b →
    ∃ c, pt c = pt a + pt b ∧ compatible_field_embeddings c b
  neg : ∃ ι : F →ₐ[base_field] F, pt ι = -pt (AlgHom.id base_field F)

def paired_differential_wedge (a b : F →ₐ[base_field] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄base_field] :=
  gram_form_eq_quadratic_of_sum base_field (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def FieldPointFunctor.triple_map_condition (G : FieldPointFunctor F) (P : ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ] (_ _ _ : F →ₐ[base_field] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ] (a b c : F →ₐ[base_field] Φ), independent_embeddings a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def FieldPointFunctor.field_point_condition (G : FieldPointFunctor F) (φ : F) (x : Fin g → F) : Prop := Dua_100 base_field x ∧ φ ≠ 0 ∧
  G.triple_map_condition fun _ _ _ a b c => paired_differential_wedge c b φ x = paired_differential_wedge a b φ x ∨ paired_differential_wedge c b φ x = -paired_differential_wedge a b φ x

def valuation_extension_comparison (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω],
    (F →ₐ[base_field] Ω) → (E →ₐ[base_field] Ω) → AbsoluteValueExtensionPoint → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω] a b s w,
    valuation_compatible s w → P F E Ω a b s w

def independent_triple_valuation_condition : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def valuation_extension_hypothesis_4 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra base_field F] [Algebra base_field E],
  (∀ (g : ℕ) (T : Fin g → F), Dua_100 base_field T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra base_field Φ) (i₁ : F →ₐ[base_field] Φ)
    (i₂ : E →ₐ[base_field] Φ), independent_embeddings i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (a : F →ₐ[base_field] Ω)
  (b : E →ₐ[base_field] Ω), (compatible_field_embeddings a b → compatible_field_embeddings b a) ∧
    (independent_embeddings a b ↔ compatible_field_embeddings a b ∧ adjoin base_field (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ] (i₁ : F →ₐ[base_field] Φ) (i₂ : E →ₐ[base_field] Φ), independent_embeddings i₁ i₂ → compatible_field_embeddings a b →
      ∃ l : Φ →ₐ[base_field] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def independent_triple_subfield_valuation_condition : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), OpenFlagRestriction E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def chart_index_type : Prop := universal_valuation_condition_1 fun F _ _ s v => (LocallyScaledValuation s v → valuation_compatible s v) ∧ ∀ g, valuation_extension_compatible_1 s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ laurent_series_embedding_condition v Set.univ (S ∪ algebraMap base_field F '' {c | s.v c ≤ 1})

def valuation_tuple_bound_1 : Prop := valuation_extension_comparison fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a) → valued_embedding_condition b w (a ∘ T) → IndependentTriple s w a b

def independent_triple_embedding_compatibility : Prop := valuation_extension_comparison fun F _ _ _ _ _ _ _ _ a b s w => IndependentTriple s w a b → IndependentTriple s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), IntegralValuationPresentation s.v (map_of_equiv_add_smul w a) T → valued_embedding_condition b w (a ∘ T)) ∧
  ∀ g, valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a) → compatible_field_embeddings a b

def FreeRing : Prop := valuation_extension_comparison fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, independent_embeddings a b → valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a) →
  IndependentTriple s w a b → laurent_series_embedding_condition w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (LocallyScaledValuation s (map_of_equiv_add_smul w b) → LocallyScaledValuation s w)

def valued_field_lifting_condition_1 : Prop := valuation_extension_comparison fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', valuation_compatible s w' → independent_embeddings a b →
  valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a) → IndependentTriple s w a b → IndependentTriple s w' a b → map_of_equiv_add_smul w' a = map_of_equiv_add_smul w a → map_of_equiv_add_smul w' b = map_of_equiv_add_smul w b → w' = w

def valuation_model_condition : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E]
  [Algebra base_field Ω] (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω) s g v u, independent_embeddings a b → valuation_extension_compatible_1 s g v → valuation_compatible s u →
    ∃ w, valuation_compatible s w ∧ map_of_equiv_add_smul w a = v ∧ map_of_equiv_add_smul w b = u ∧ IndependentTriple s w a b

def relative_valuation_condition : Prop := valuation_extension_comparison fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  independent_embeddings a b → LocallyScaledValuation s w → IntegralValuationFrame s (map_of_equiv_add_smul w a) T → IntegralValuationFrame s (map_of_equiv_add_smul w b) T' →
    (IndependentTriple s w a b ↔ IntegralDifferentialBasis w (Fin.append (a ∘ T) (b ∘ T')))

def independent_triple_of_composition : Prop := valuation_extension_comparison fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra base_field Φ]
  (i₁ i₂ c : F →ₐ[base_field] Φ) (l : Φ →ₐ[base_field] Ω) (u : F →ₐ[base_field] E), independent_embeddings i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → valuation_extension_compatible_1 s g (map_of_equiv_add_smul w b) → valuation_extension_compatible_1 s g (map_of_equiv_add_smul w (l.comp c)) → IndependentTriple s w b e →
    IndependentTriple s (map_of_equiv_add_smul w l) c i₁ → IndependentTriple s w (l.comp c) e

def independent_triple_valuation_descent_condition : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra base_field F] [Algebra base_field Φ] (a b c : F →ₐ[base_field] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), independent_embeddings a b → independent_embeddings c b → Dua_100 base_field x →
  φ ≠ 0 → paired_differential_wedge c b φ x = paired_differential_wedge a b φ x ∨ paired_differential_wedge c b φ x = -paired_differential_wedge a b φ x → LocallyScaledValuation s w → IndependentTriple s w a b →
  top_form_bound s (map_of_equiv_add_smul w a) (gram_form_eq_quadratic_of_sum base_field φ x) t₁ → top_form_bound s (map_of_equiv_add_smul w b) (gram_form_eq_quadratic_of_sum base_field φ x) t₂ →
    ∃ t₃, top_form_bound s (map_of_equiv_add_smul w c) (gram_form_eq_quadratic_of_sum base_field φ x) t₃ ∧ t₁ ≤ t₃ ∧ (IndependentTriple s w c b ↔ t₃ = t₁)

def laurent_embedding_valuation_comparison : Prop := valuation_extension_comparison fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield base_field) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : base_field), IndependentTriple s w a b → compatible_with_subfield s L → π ∈ L → (∀ c ∈ L, algebraMap base_field F c ∈ K₁) →
  (∀ c ∈ L, algebraMap base_field E c ∈ K₂) → PrimePowerFiberScaling s (map_of_equiv_add_smul w a) K₁ π → PrimePowerFiberScaling s (map_of_equiv_add_smul w b) K₂ π₂ →
    PrimePowerFiberScaling s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ laurent_series_embedding_condition w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def torus_place_compatibility : Prop := ∀ s : AbsoluteValueExtensionPoint, ∃ L : Subfield base_field, compatible_with_subfield s L ∧ ∀ (F : Type) [Field F] [Algebra base_field F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap base_field F c) = s.v c) → PrimePowerFiberScaling s v K π →
    PrimePowerFiberScaling s v (Subfield.closure (K ∪ algebraMap base_field F '' L)) π

def simultaneous_prime_power_fiber_scaling : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset base_field), LocallyScaledValuation s v →
  LocallyScaledValuation s v' → ∃ (L : Subfield base_field) (π : base_field), compatible_with_subfield s L ∧ π ∈ L ∧ (C : Set base_field) ⊆ L ∧
    PrimePowerFiberScaling s v (Subfield.closure (S ∪ algebraMap base_field F '' L)) π ∧
    PrimePowerFiberScaling s v' (Subfield.closure (S ∪ algebraMap base_field F '' L)) π

def relative_valuation_bound_2 : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield base_field)
  (K : Subfield F) (π : base_field) (t : ℝ≥0), compatible_with_subfield s L → π ∈ L → (∀ c ∈ L, algebraMap base_field F c ∈ K) → PrimePowerFiberScaling s v K π →
  adjoin base_field (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → Dua_100 base_field x → φ ≠ 0 → top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def field_family_relation_condition (P : ∀ (F : Type) [Field F] [Algebra base_field F], FieldPointFunctor F → AbsoluteValueExtensionPoint → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra base_field F] G s g, P F G s g

def intermediate_field_valuation_condition_1 : Prop := field_family_relation_condition fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra base_field E] [Algebra base_field Ψ] (c : F →ₐ[base_field] Ψ) (e : E →ₐ[base_field] Ψ) (a : F →ₐ[base_field] E), Dua_100 base_field T →
  independent_embeddings c e → ∃ τ : Ψ ≃ₐ[base_field] Ψ, (∀ y, τ (e y) = e y) ∧ independent_embeddings ((τ : Ψ →ₐ[base_field] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[base_field] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def independent_triple_membership_transfer : Prop := field_family_relation_condition fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.field_point_condition φ x →
  weighted_local_height s φ x < ⊤ → valuation_extension_compatible_1 s g v → valuation_extension_compatible_1 s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, top_form_bound s y (gram_form_eq_quadratic_of_sum base_field φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.triple_map_condition fun _ _ _ a b c => ∀ w, LocallyScaledValuation s w → IndependentTriple s w a b → map_of_equiv_add_smul w a ∈ 𝒞 → map_of_equiv_add_smul w b ∈ 𝒞 → map_of_equiv_add_smul w c ∈ 𝒞

def valuation_lift_with_prescribed_residue : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), valuation_extension_compatible_1 s g v →
  valuation_compatible s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap base_field F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap base_field Ω c, h'⟩) →
    ∃ a : F →ₐ[base_field] Ω, map_of_equiv_add_smul w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def SemilinearNormComparison : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra base_field F] [Algebra base_field Φ] (a b c : F →ₐ[base_field] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), independent_embeddings a b → valuation_compatible s w → IndependentTriple s w a b → valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a) →
  valuation_extension_compatible_1 s g (map_of_equiv_add_smul w c) → ¬IndependentTriple s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[base_field] Ω), valuation_compatible s w₀ ∧ map_of_equiv_add_smul w₀ l = w ∧ map_of_equiv_add_smul w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, valued_embedding_condition (l.comp a) w₀ ![l' (a f)]

def valued_extension_condition_2 : Prop := universal_valuation_condition_1 fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[base_field] Ψ) (ρ δ : ℝ≥0), valuation_compatible s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def FieldPointFunctor.ArithmeticChartSizeBound (G : FieldPointFunctor F) (s : AbsoluteValueExtensionPoint) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra base_field Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[base_field] Ψ) (e : Ω →ₐ[base_field] Ψ)
    (τ : Ψ ≃ₐ[base_field] Ψ) (ρ : ℝ≥0), valuation_compatible s W ∧ map_of_equiv_add_smul W e = w₀ ∧ IndependentTriple s W c e ∧ valuation_extension_compatible_1 s g (map_of_equiv_add_smul W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[base_field] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def valuation_tower_compatibility_4 : Prop := field_family_relation_condition fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[base_field] Ω) (x : Valuation F ℝ≥0), valuation_compatible s w₀ → map_of_equiv_add_smul w₀ u' = map_of_equiv_add_smul w₀ u → valuation_extension_compatible_1 s g (map_of_equiv_add_smul w₀ u) →
  valuation_extension_compatible_1 s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.triple_map_condition fun _ _ _ a b c => ∀ w, LocallyScaledValuation s w →
    IndependentTriple s w a b → map_of_equiv_add_smul w a = map_of_equiv_add_smul w₀ u → map_of_equiv_add_smul w b = x → IndependentTriple s w c a ∧ valuation_extension_compatible_1 s g (map_of_equiv_add_smul w c)) →
      G.ArithmeticChartSizeBound s g w₀ (G.pt u' - G.pt u)

def rational_exponent_condition : Prop := field_family_relation_condition fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[base_field] Ω) (ν : F →ₐ[base_field] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id base_field F) → map_of_equiv_add_smul η ν = η → valuation_extension_compatible_1 s g η → map_of_equiv_add_smul w₀ a = η → map_of_equiv_add_smul w₀ a' = η →
    G.ArithmeticChartSizeBound s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬valued_embedding_condition a w₀ ![a' f]

def intermediate_field_valuation_principle : Prop := field_family_relation_condition fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[base_field] F) (m : ℕ) η (t : ℝ≥0),
  G.field_point_condition φ x → weighted_local_height s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id base_field F) → map_of_equiv_add_smul η ν = η →
    top_form_bound s η (gram_form_eq_quadratic_of_sum base_field φ x) t → weighted_local_height s φ x ≤ t

def finite_valuation_extensions : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
