module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev base_field : Type := AlgebraicClosure ℚ

structure AbsoluteValueExtensionPoint where
  v : Valuation base_field ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def gram_form_eq_quadratic_of_sum (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def Dua_100 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def OpenFlagRestriction (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def IntegralValuationPresentation (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def valuation_tuple_condition (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ}

structure LocallyScaledValuation (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap base_field F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : base_field), (S : Set F) ⊆ K ∧ algebraMap base_field F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure IntegralDifferentialBasis (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : Dua_100 base_field T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D base_field F f = ∑ i, a i • KaehlerDifferential.D base_field F (T i)

structure IntegralValuationFrame (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : LocallyScaledValuation s v
  frame : IntegralDifferentialBasis v T
  pow_dvd_of_mem_sup_span : IntegralValuationPresentation s.v v T
  valuation_growth_of_transcendental : valuation_tuple_condition v T
  etale : ∃ y, OpenFlagRestriction (adjoin base_field (Set.range T)) v y

def top_form_bound (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄base_field]) (t : ℝ≥0) : Prop :=
  LocallyScaledValuation s v ∧ ∃ T ψ, IntegralDifferentialBasis v T ∧ ω = gram_form_eq_quadratic_of_sum base_field ψ T ∧ v ψ = t

def weighted_local_height (s : AbsoluteValueExtensionPoint) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t), t

def independent_embeddings {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra base_field F₁] [Algebra base_field F₂] (i₁ : F₁ →ₐ[base_field] F)
    (i₂ : F₂ →ₐ[base_field] F) : Prop := IsCompositum_1 (algebraMap base_field F₂) (algebraMap base_field F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def independent_embedding_ranges {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)] (i : ∀ j, E j →ₐ[base_field] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent base_field x →
      LinearIndependent (adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def universal_valuation_condition_1 (P : ∀ (F : Type) [Field F] [Algebra base_field F], AbsoluteValueExtensionPoint → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra base_field F] s v, P F s v

def forall_field_towers (P : ∀ (E F : Type) [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] [Algebra E F]
    [IsScalarTower base_field E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] [Algebra E F] [IsScalarTower base_field E F], P E F

def gram_sum_zero_base_change : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, gram_form_eq_quadratic_of_sum L (φ j) (x j) = 0 → ∑ j, gram_form_eq_quadratic_of_sum L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, Dua_100 L T) →
      ∑ j, gram_form_eq_quadratic_of_sum L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, gram_form_eq_quadratic_of_sum L (φ j) (x j) = 0)

def intermediate_valuation_restriction : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → gram_form_eq_quadratic_of_sum L φ f = gram_form_eq_quadratic_of_sum L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ gram_form_eq_quadratic_of_sum L 1 T ≠ 0) ∧
  (Dua_100 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = gram_form_eq_quadratic_of_sum L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → Dua_100 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def product_evaluation_congr : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)]
  (F : Type) [Field F] [Algebra base_field F] (i : ∀ j, E j →ₐ[base_field] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, Dua_100 base_field (x j)) →
  (∀ j, gram_form_eq_quadratic_of_sum base_field (φ j) (x j) = gram_form_eq_quadratic_of_sum base_field (ψ j) (f j)) →
    gram_form_eq_quadratic_of_sum base_field (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      gram_form_eq_quadratic_of_sum base_field (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def is_valuation_extension : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def subfield_valuation_compatibility : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), IsCompositum_1 a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def local_section_derivative_bound : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, IntegralValuationPresentation u v T

def weighted_extension_compatibility : Prop := ∀ s : AbsoluteValueExtensionPoint, LocallyScaledValuation s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : base_field), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def valuation_unit_denominator : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), LocallyScaledValuation s u → adjoin E (Set.range T) = ⊤ → IntegralValuationPresentation u v T → LocallyScaledValuation s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def bounded_rational_representation_1 : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  LocallyScaledValuation s (v.comap (algebraMap E F)) → OpenFlagRestriction E v y → LocallyScaledValuation s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def lifted_basis_of_integral_valuation_presentation : Prop := (forall_field_towers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  LocallyScaledValuation s (v.comap (algebraMap E F)) → OpenFlagRestriction E v y → IntegralDifferentialBasis (v.comap (algebraMap E F)) T →
    IntegralDifferentialBasis v (algebraMap E F ∘ T)) ∧ universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin base_field (Set.range T) = ⊤ → IntegralValuationPresentation s.v v T → IntegralDifferentialBasis v T

def integral_presentation_of_lifted_basis : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  LocallyScaledValuation s v → IntegralDifferentialBasis v T → IntegralValuationPresentation s.v v T

def integral_dual_tangent_family_criterion : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  Dua_100 base_field T → IntegralValuationPresentation s.v v T → ∃ T' : Fin g → F, Dua_100 base_field T' ∧ IntegralValuationPresentation s.v v T' ∧ valuation_tuple_condition v T'

def dual_tangent_integrality : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  LocallyScaledValuation s v → Dua_100 base_field T → valuation_tuple_condition v T → ∃ y, OpenFlagRestriction (adjoin base_field (Set.range T)) v y

def weighted_valuation_extension_condition_1 : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, LocallyScaledValuation s v → Dua_100 base_field T → IntegralValuationPresentation s.v v T → ∃ T' : Fin g → F, IntegralValuationFrame s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄base_field]) t, top_form_bound s v ω t → (∃ T ψ, IntegralValuationFrame s v T ∧ ω = gram_form_eq_quadratic_of_sum base_field ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = gram_form_eq_quadratic_of_sum base_field φ f → t ≤ v φ

def subfield_valuation_restriction_condition : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : base_field),
  IntegralValuationFrame s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → base_field),
    LocallyScaledValuation s v' ∧ IntegralDifferentialBasis v' (fun i => (T i - algebraMap base_field F (t i)) / algebraMap base_field F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap base_field F a) ≤ s.v c

def CommonMeasureFamily : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : base_field) (R : ℝ≥0),
  LocallyScaledValuation s v → valuation_tuple_condition v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : base_field) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap base_field F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def power_nonresonance : Prop := universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), IntegralValuationFrame s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, IntegralDifferentialBasis v (Function.update T i u)

def is_valuation_preserving : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : base_field) (σ : F ≃ₐ[E] F), finrank E F = s.p → LocallyScaledValuation s (v.comap (algebraMap E F)) →
  IntegralDifferentialBasis (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap base_field F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap base_field F ζ * z → LocallyScaledValuation s v ∧
    IntegralDifferentialBasis v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap base_field F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < weighted_local_height s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    top_form_bound s v (gram_form_eq_quadratic_of_sum base_field (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def intermediate_field_valuation_condition_16 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra base_field F₁] [Algebra base_field F₂]
  [Algebra base_field F] (i₁ : F₁ →ₐ[base_field] F) (i₂ : F₂ →ₐ[base_field] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), independent_embeddings i₁ i₂ → LocallyScaledValuation s v₁ → IntegralValuationFrame s v₂ T → ∃ v : Valuation F ℝ≥0, LocallyScaledValuation s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def weighted_local_height_le_base_change : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (s : AbsoluteValueExtensionPoint) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * weighted_local_height s φ x ≤ weighted_local_height s (algebraMap E F φ) (algebraMap E F ∘ x)

def extension_product_bound : Prop := forall_field_towers fun E₁ F₁ _ _ _ _ _ _ => forall_field_towers fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra base_field F] (i₁ : F₁ →ₐ[base_field] F) (i₂ : F₂ →ₐ[base_field] F) (s : AbsoluteValueExtensionPoint) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[base_field] F) (y : F)
  (ζ : base_field), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → independent_embeddings i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap base_field F ζ * (σ y * τ y) → s.v l * (weighted_local_height s φ₁ x₁ * weighted_local_height s φ₂ x₂) ≤
    weighted_local_height s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * weighted_local_height s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def weighted_valuation_extension : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), Dua_100 base_field x → Dua_100 base_field T → IntegralValuationPresentation s.v v T →
    ∃ T' : Fin g → E, Dua_100 base_field T' ∧ IntegralValuationPresentation s.v (v.comap (algebraMap E F)) T'

def weighted_intermediate_valuation_condition_1 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)]
  (F : Type) [Field F] [Algebra base_field F] (i : ∀ j, E j →ₐ[base_field] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : AbsoluteValueExtensionPoint)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, Dua_100 base_field (x j)) →
    weighted_local_height s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, weighted_local_height s (φ j) (x j)

def ValuedSubspaceAxioms : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : base_field, c ≠ 0 → weighted_local_height s (algebraMap base_field E c * φ) x = s.v c * weighted_local_height s φ x) ∧
    ∀ j : E ≃ₐ[base_field] F, weighted_local_height s (j φ) (j ∘ x) = weighted_local_height s φ x

end w_arith.AbelianHeights_1.Dual
