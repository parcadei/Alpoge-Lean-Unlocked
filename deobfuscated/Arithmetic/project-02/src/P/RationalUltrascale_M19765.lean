import P.AuxiliarySizeBounds_M83536

noncomputable section
namespace w_arith.SmoothCurve_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace witt_homogeneous_certificate

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev combine_projector_height_bounds (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def section_has_value (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : combine_projector_height_bounds t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def generic_point_morphism (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def IsRegularOn_1 (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ localRing_1 z

def projective_pullback_compatible (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def local_value_condition (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  combine_projector_height_bounds p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, has_rational_function_value p f z

end

def number_field_valuation_condition_4 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ localRing_1 z} ∧
  IsOpen {z | is_unit_at z f} ∧ ∀ z, f ∈ localRing_1 z → (is_unit_at z f ↔ ¬ regular_at_point z f)) ∧
  (∀ y z : X, z ⤳ y → localRing_1 y ≤ localRing_1 z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ localRing_1 z ∧ (is_unit_at z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def ded_100 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : localRing_1 (combine_projector_height_bounds p) →+* L, (∀ f z, has_rational_function_value p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ is_unit_at (combine_projector_height_bounds p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, combine_projector_height_bounds p ∈ U →
    (has_rational_function_value p (X.presheaf.germ U _ h a) z ↔ section_has_value p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      combine_projector_height_bounds (spec σ ≫ p) = combine_projector_height_bounds p ∧ ∀ f z', has_rational_function_value (spec σ ≫ p) f z' ↔ ∃ z, has_rational_function_value p f z ∧ σ z = z'

def ultrascale_valuation_condition : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (combine_projector_height_bounds t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, section_has_value t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ combine_projector_height_bounds t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, section_has_value t g z → section_has_value (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, combine_projector_height_bounds t ∈ V →
      (section_has_value t (π.appLE V' V h g) z ↔ section_has_value (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, section_has_value t g (φ g))

def ultrafilter_rational_value_lifting : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), ultrafilter_map_condition 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, combine_projector_height_bounds q ∈ U → ∀ᶠ k in 𝒰, combine_projector_height_bounds (p k) ∈ U) ∧
      ∀ f z, has_rational_function_value q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, has_rational_function_value (p k) f (w k)

def local_dedekind_condition : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, combine_projector_height_bounds p ⤳ y ∧ ∀ f ∈ localRing_1 y, ∃ z ∈ O, has_rational_function_value p f z

def uniform_local_value_cover : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn_1 (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), InvariantBoundaryPotential β → ∃ i, local_value_condition p (β N) (U i) (S i)

def intermediate_field_valuation_comparison_1 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  IsRegularOn_1 (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, IsRegularOn_1 U (a j) ∧ projective_pullback_compatible π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def uniform_local_values_under_base_change : Prop := ∀ (Φ : SchemeFamilyOverRationals) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn_1 (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, IsRegularOn_1 (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), InvariantBoundaryPotential β → ∃ i, local_value_condition p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), InvariantBoundaryPotential β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, local_value_condition q (β' N) (U j) (S' i j)

def absolute_value_valuation_compatibility : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  combine_projector_height_bounds (generic_point_morphism Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ localRing_1 (i z), ∃ f', has_rational_function_value (generic_point_morphism Y ≫ i) f f' ∧
    f' ∈ localRing_1 z ∧ (is_unit_at z f' ↔ is_unit_at (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, combine_projector_height_bounds p = z → (has_rational_function_value (p ≫ i) f a ↔ has_rational_function_value p f' a)

def ultrascale_arithmetic_valuation_condition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F),
    generic_point_morphism C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ localRing_1 z) ∧
    ∀ (x : C.FieldValuedPoint) f a, has_rational_function_value x.1 f a ↔ regular_at_point x.exists_balanced_affine_rescaling (f - algebraMap F _ a)

def affine_open_dedekind_model : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = exists_polynomial_of_independent_ratios U → AffineDedekindModel B

def number_field_valuation_condition_45 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) τ,
    witt_point_condition x τ →
  Transcendental F τ ∧ τ ∈ localRing_1 x.exists_balanced_affine_rescaling ∧ ∀ f ∈ localRing_1 x.exists_balanced_affine_rescaling, ∃ e ∈ localRing_1 x.exists_balanced_affine_rescaling,
    D F _ f = e • D F _ τ

def number_field_valuation_bound_20 : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def quadratic_presentation_height_base_change : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : SmoothCurve_1 F) (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  is_curve_cover p → QuadraticAlgebraPresentation n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    QuadraticAlgebraPresentation n z' G' ∧ bivariate_height_1 G' = finrank F E * bivariate_height_1 G

def RationalUltrascale : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E) (x : C.FieldValuedPoint) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → point_height_condition x T m h → witt_point_condition x τ → (Set.range α').Finite →
  (∀ v, Wei_100 x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → embedding_pair_size σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, Wei_100 x T m τ (s' v) (α' v) ∧ local_differential_bound_1 (((N : C.field) * s' v) • exists_joint_modular_model E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def curve_point_height_condition_1 {E : Type} [Field E] [NumberField E] {C : SmoothCurve_1 E} (x : C.FieldValuedPoint) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), witt_point_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, Wei_100 x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, bounded_triple τ M H z) ∧ ∀ β : ℕ+ → Set E, InvariantBoundaryPotential β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, InvariantBoundaryPotential β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, AuxiliarySizeBounds (β' N) m y.1 z

def has_product_formula : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve_1 E) (x : C.FieldValuedPoint) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  curve_point_height_condition_1 x a b m k M N H → point_height_condition x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def ExponentialIntegrabilityBounds {F : Type} [Field F] (C : SmoothCurve_1 F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ formsOn_1 F (localRing_1 y : Set C.field) ↔ s / c y ∈ localRing_1 y

def exists_section_unit_at_point : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) t c, ExponentialIntegrabilityBounds C t c →
  0 < C.prime_matrix_condition_of_siegel_geometry → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ localRing_1 z) ∧ is_unit_at y (s / c y ^ m)

def exists_local_regular_differential_data : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), ∃ t c, ExponentialIntegrabilityBounds C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ regular_differential_on C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, is_unit_at z (e / c z)

end witt_homogeneous_certificate

namespace SchemeFamilyOverRationals
open witt_homogeneous_certificate
variable (Φ : SchemeFamilyOverRationals)

abbrev K : Type := Φ.X.functionField

def ApproximateInvariantBounds (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def admissible_place (z : Φ.X) : Prop := ∃ f ∈ localRing_1 z, ∃ e, Φ.ApproximateInvariantBounds (Φ.c z) f e ∧ is_unit_at z e

def parameter_condition_1 (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.admissible_place z

structure FinitePadicDifferentialData where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  is_affine_open : IsAffineOpen V

def FinitePadicDifferentialData.A {Φ : SchemeFamilyOverRationals} (P : Φ.FinitePadicDifferentialData) : Type := Γ(Φ.T, P.V)

def FinitePadicDifferentialData.B {Φ : SchemeFamilyOverRationals} (P : Φ.FinitePadicDifferentialData) : Type := Γ(Φ.X, P.U)

instance (P : Φ.FinitePadicDifferentialData) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.FinitePadicDifferentialData) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.FinitePadicDifferentialData) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def FinitePadicDifferentialData.ι {Φ : SchemeFamilyOverRationals} (P : Φ.FinitePadicDifferentialData) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure AnalyticLocalSection extends Φ.FinitePadicDifferentialData where
  e : Φ.K
  δ : Derivation toFinitePadicDifferentialData.A toFinitePadicDifferentialData.B toFinitePadicDifferentialData.B
  delta_condition : relative_derivation_condition_1 δ
  nodal : mordell_derivation_hypothesis δ
  slope : ∀ a, Φ.ApproximateInvariantBounds e (toFinitePadicDifferentialData.ι a) (toFinitePadicDifferentialData.ι (δ a))
  unit : ∀ z ∈ U, is_unit_at z (e / Φ.c z)

theorem exists_siegel_combination_matrix (y : Φ.X) : ∃ χ : Φ.AnalyticLocalSection, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.exists_chart_for_parameter_fiber y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure CompatibleCoordinateModel extends Φ.AnalyticLocalSection where
  n : ℕ
  u : Fin n → toFinitePadicDifferentialData.B
  γ : Fin n → Fin n → toFinitePadicDifferentialData.B
  g : Set toFinitePadicDifferentialData.A
  h : toFinitePadicDifferentialData.A → Fin n → toFinitePadicDifferentialData.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.parameter_condition_1 τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def CompatibleCoordinateModel.period_generator_1 {Φ : SchemeFamilyOverRationals} (P : Φ.CompatibleCoordinateModel) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure DifferentialMatrixModel (E : Type) [Field E] : Type 1 where
  C : SmoothCurve_1 E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E)

abbrev DifferentialMatrixModel.q : Spec (.of φ.C.field) ⟶ Φ.X := generic_point_morphism φ.C.X ≫ φ.i

def DifferentialMatrixModel.root_translation_compatible (P : Φ.FinitePadicDifferentialData) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  combine_projector_height_bounds φ.q ∈ P.U ∧ (∀ g, section_has_value φ.t (V := P.V) g (t g)) ∧ ∀ a, has_rational_function_value φ.q (P.ι a) (ρ a)

def DifferentialMatrixModel.IsForm_1 (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.ApproximateInvariantBounds (Φ.c (combine_projector_height_bounds φ.q)) f e → has_rational_function_value φ.q f f' →
  has_rational_function_value φ.q e e' → D E φ.C.field f' = e' • ϑ

end SchemeFamilyOverRationals

namespace witt_homogeneous_certificate
open SchemeFamilyOverRationals

def AlmostSuperadditiveObservable : Prop := ∀ (Φ : SchemeFamilyOverRationals) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, is_unit_at z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → is_unit_at z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ localRing_1 y, ∃ e ∈ localRing_1 y, Φ.ApproximateInvariantBounds (Φ.c y) f e

def valuation_absolute_value_condition_2 : Prop := ∀ Φ : SchemeFamilyOverRationals, IsOpen {z | Φ.admissible_place z} ∧ IsOpen {τ | Φ.parameter_condition_1 τ} ∧
  ∀ χ : Φ.AnalyticLocalSection, ∀ z ∈ χ.U, Φ.admissible_place z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def PolynomialReconstructionConditions : Prop := ∀ Φ : SchemeFamilyOverRationals, ∃ (n : ℕ) (P : Fin n → Φ.CompatibleCoordinateModel), ⨆ j, (P j).U = ⊤

def forall_differential_models (P : ∀ {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] [CharZero E], Φ.DifferentialMatrixModel E → Prop) : Prop :=
  ∀ (Φ : SchemeFamilyOverRationals) (E : Type) [Field E] [CharZero E] (φ : Φ.DifferentialMatrixModel E), P φ

def polynomial_level_space : Prop := forall_differential_models fun {Φ E} _ _ φ => ∀ P : Φ.FinitePadicDifferentialData, (combine_projector_height_bounds φ.q ∈ P.U → ∃ t ρ, φ.root_translation_compatible P t ρ) ∧
  ∀ t ρ, φ.root_translation_compatible P t ρ → projective_polynomial_condition t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = exists_polynomial_of_independent_ratios (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def differential_model_place_and_parameter_laws : Prop := forall_differential_models fun {Φ _} _ _ φ => (∀ z, Φ.admissible_place (φ.i z)) ∧ Φ.parameter_condition_1 (combine_projector_height_bounds φ.t)

def witt_polynomial_atlas_condition : Prop := forall_differential_models fun φ => ∃ ϑ, φ.IsForm_1 ϑ

def atlas_exponent_condition : Prop := forall_differential_models fun {Φ E} _ _ φ => ∀ ϑ, φ.IsForm_1 ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  has_rational_function_value φ.q (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q)) κ ∧ (∀ f ∈ localRing_1 z, ∃ e ∈ localRing_1 z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ localRing_1 z, ∃ e, is_unit_at z e ∧ D E φ.C.field f = (e * κ) • ϑ

def weighted_frame_polynomials_of_specialization : Prop := ∀ (Φ : SchemeFamilyOverRationals) (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (x : φ.C.FieldValuedPoint),
  ∃ (τ κ : φ.C.field) (l : E), witt_point_condition x τ ∧ l ≠ 0 ∧ φ.IsForm_1 (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ localRing_1 (φ.i z)) → has_rational_function_value φ.q (η / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' →
    has_rational_function_value (x.1 ≫ φ.i) (η / Φ.c (combine_projector_height_bounds (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → Wei_100 x T m τ (η' * κ ^ m) (α * l ^ m)

def smooth_relative_curve_of_parameter_condition : Prop := ∀ (Φ : SchemeFamilyOverRationals) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.parameter_condition_1 τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def valuation_ramification_condition : Prop := ∀ (Φ : SchemeFamilyOverRationals) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.parameter_condition_1 (combine_projector_height_bounds t) →
  ∃ φ : Φ.DifferentialMatrixModel E, φ.t = t

def local_degree_bound : Prop := forall_differential_models fun {Φ E} _ _ φ => ∀ (P : Φ.FinitePadicDifferentialData) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, section_has_value φ.t (V := P.V) g (t g)) → projective_polynomial_condition t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def linear_forms_subspace_of_basic_open : Prop := ∀ (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) (g : P.A), relative_scheme_condition_1 Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.parameter_condition_1 τ) → linear_forms_subspace_condition P.B g

def kernel_continuity_condition {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, is_unit_at z (c y / c z)

def function_field_family_condition (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), kernel_continuity_condition c →
    BoundedIntegralFrame c s r k → P c s r k

def WeightedPolynomialBound : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), kernel_continuity_condition c → coordinate_pair_condition π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ localRing_1 z) ∧ ∀ z ∈ W i, is_unit_at z (η i / c z ^ m)

def valuation_coordinate_bound : Prop := function_field_family_condition fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, is_unit_at z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ localRing_1 z

def weighted_rational_value_identity : Prop := function_field_family_condition fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), rational_functions_take_values p s a → rational_functions_take_values p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → has_rational_function_value p G G' →
    has_rational_function_value p (η / c (combine_projector_height_bounds p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def exists_finite_auxiliary_size_witnesses : Prop := ∀ (Φ : SchemeFamilyOverRationals) (P : Φ.CompatibleCoordinateModel) (n m : ℕ) (N : ℕ+), relative_scheme_condition_1 Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.IsForm_1 (κ • D E _ τ) → QuadraticAlgebraPresentation n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, bounded_triple τ M (c * (bivariate_height_1 G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        InvariantBoundaryPotential β → local_value_condition φ.q (β N) P.U (insert (η / P.e ^ m) P.period_generator_1) →
          has_rational_function_value φ.q (η / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' → ∃ z ∈ Z, AuxiliarySizeBounds (β (N * N')) m (η' * κ ^ m) z

def curve_point_height_of_bivariate_height : Prop := ∀ (Φ : SchemeFamilyOverRationals) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  coordinate_pair_condition Φ.π Φ.c → relative_scheme_condition_1 Φ.π → BoundedIntegralFrame Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (x : φ.C.FieldValuedPoint) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, QuadraticAlgebraPresentation n z G → rational_functions_take_values (x.1 ≫ φ.i) s a → rational_functions_take_values (x.1 ≫ φ.i) r b →
      curve_point_height_condition_1 x a b m k M N (c * (bivariate_height_1 G + finrank ℚ E))

end witt_homogeneous_certificate
end w_arith.SmoothCurve_1
