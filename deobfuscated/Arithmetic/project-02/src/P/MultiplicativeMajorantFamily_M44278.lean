import P.ExistsFixedTripotentOfIdempotent_M50522

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve_1 IsLocalRing

def uniform_field_map_condition (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : SmoothCurve_1 F)
    (C' : SmoothCurve_1 E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve_1 F)
    (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    is_curve_cover p → P C C' f i

def chern_number_inequality : Prop := uniform_field_map_condition fun {_ E} _ _ _ _ _ C C' _ f i => IntegralProjectiveFamily C' f i → 2 ≤ C.prime_matrix_condition_of_siegel_geometry →
  finrank (𝓞 E) (integral_differential_tensor_lattice C' f i 1) = C.prime_matrix_condition_of_siegel_geometry ∧ ∀ m ≥ 2, finrank (𝓞 E) (integral_differential_tensor_lattice C' f i m) = (2 * m - 1) * (C.prime_matrix_condition_of_siegel_geometry - 1)

def majorant_bogomolov_miyaoka_yau_condition : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve_1 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IntegralProjectiveFamily C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ section_condition_at (Limits.pullback.snd f o) y 0

def bogomolov_miyaoka_yau_bound (g d : ℕ) (ε A : ℝ) : Prop := uniform_field_map_condition fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g →
  ValuationPatchCover C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → integral_differential_tensor_lattice C' f i 1) (ξ₂ : Fin n₂ → integral_differential_tensor_lattice C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IntegralDifferentialBasis C' f i 1 ξ₁ s₁ t₁ → IntegralDifferentialBasis C' f i 2 ξ₂ s₂ t₂ →
  κ = differential_tensor_weight C' 2 ξ₂ s₂ t₂ / finrank F E - differential_tensor_weight C' 2 ξ₁ s₁ t₁ / finrank F E → δ = arithmetic_scheme_invariant f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | exists_fixed_tripotent_of_idempotent C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * exists_fixed_tripotent_of_idempotent C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : exists_fixed_tripotent_of_idempotent C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : exists_fixed_tripotent_of_idempotent C l ≠ 0), (local_component_lifting C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : exists_fixed_tripotent_of_idempotent C l ≠ 0), ((2 * g + 1) / (g - 1) * local_component_lifting C l + ε) * N l + A

def MultiplicativeMajorantFamily : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, bogomolov_miyaoka_yau_bound g d ε A

def bogomolov_miyaoka_yau_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve_1 F), ∀ C : SmoothCurve_1 F, C.prime_matrix_condition_of_siegel_geometry = g → (∀ l, exists_fixed_tripotent_of_idempotent C l ≠ 0 → bogomolov_miyaoka_yau_bound_1 C l m) →
    ∃ j, C.uniform_curve_point_bound (T j)

def branch_index_type : Prop := ∀ m : ℕ, ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧ exists_fixed_tripotent_of_idempotent C l ≠ 0 ∧
  bogomolov_miyaoka_yau_bound_1 C l m

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
