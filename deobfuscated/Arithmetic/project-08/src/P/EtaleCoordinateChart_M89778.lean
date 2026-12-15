import P.Bounded_M04549

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure ReciprocalAffineCharts (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (exists_seq_lift_with_algebraic_extension R φ)) ⟶ X
  b : Spec (.of (exists_seq_lift_with_algebraic_extension R φ⁻¹)) ⟶ X
  first_chart_condition : IsOpenImmersion a
  second_chart_condition : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  reduced_period_matrix_estimate : a ≫ t = spec (algebraMap R _)
  inr_desc_1 : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := exists_seq_lift_with_algebraic_extension R φ))).toRingHom) a b

def valuation_tuple_compatibility : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, constants_1 t a ∈ W) → ∃! x : X, Dominates_1 W (localRing_1 x)

def affine_chart_data : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, constants_1 t a ∈ exists_polynomial_of_independent_ratios U) ∧ (∀ f, f ∈ exists_polynomial_of_independent_ratios U ↔ ∀ x ∈ U, f ∈ localRing_1 x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ localRing_1 x, ∃ s ∈ exists_polynomial_of_independent_ratios U, s ≠ 0 ∧ s⁻¹ ∈ localRing_1 x ∧ s * f ∈ exists_polynomial_of_independent_ratios U) ∧
      ∀ W : ValuationSubring X.functionField, exists_polynomial_of_independent_ratios U ⊆ W → ∃ x ∈ U, Dominates_1 W (localRing_1 x))

def EtaleCoordinateChart : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (constants_1 t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' exists_polynomial_of_independent_ratios U ∧ AnalyticGroupCoordinatesAtOne B z

def number_field_valuation_hypothesis_5 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (constants_1 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), SmoothValuationAtlas 𝒜

def differential_system_condition_3 (P : ∀ {F : Type} [Field F] (C : SmoothCurve_1 F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def exists_integral_model_1 : Prop := differential_system_condition_3 fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (constants_1 t a) = algebraMap F C.field a

def geometric_valuation_condition : Prop := differential_system_condition_3 fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def valuative_scheme_condition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F), sharp_mordell_conjecture F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = localRing_1 x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def valuation_center_condition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def is_adapted_family : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F),
  ∃ e : C.FieldValuedPoint ≃ exists_finsupp_finite_place_exponents F C.field, ∀ x, (e x).1.toSubring = localRing_1 x.exists_balanced_affine_rescaling

def compatible_chart_subalgebras : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F) (U V : C.X.Opens), C.Isc_100 U V →
  ∃ A B : Subalgebra F C.field, field_coordinate_relations A B ∧ C.period_generator_1 U = A.toSubmodule ∧ C.period_generator_1 V = B.toSubmodule ∧
    C.period_generator_1 (U ⊓ V) = (A ⊔ B).toSubmodule

def bombieri_lang_height_hypothesis : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve_1 F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def polynomial_aux_type : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ exists_seq_lift_with_algebraic_extension R φ ⊔ exists_seq_lift_with_algebraic_extension R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ exists_seq_lift_with_algebraic_extension R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := exists_seq_lift_with_algebraic_extension R φ) (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := exists_seq_lift_with_algebraic_extension R φ) (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom)

def PoleBoundData : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (ReciprocalAffineCharts R φ)

def valuative_scheme_condition_1 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ReciprocalAffineCharts R φ), IsSeparated G.t

def reciprocal_chart_properness_and_smoothness : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ReciprocalAffineCharts R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (exists_seq_lift_with_algebraic_extension R ψ)) → Smooth G.t)

def has_valuation_center : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : ReciprocalAffineCharts O φ), φ ≠ 0 → ∃ (G' : ReciprocalAffineCharts F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def geometrically_integral_of_transcendental : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : ReciprocalAffineCharts F φ),
  IsFunctionField_1 F K → Transcendental F φ → GeometricallyIntegral G.t

def exists_smooth_curve_with_compatible_charts : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : ReciprocalAffineCharts F φ),
  IsFunctionField_1 F K → Transcendental F φ → ∃ (C : SmoothCurve_1 F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.Isc_100 U V

def reduction_at_place : Prop := ∀ (g r : ℕ) (ε B : ℝ), sharp_mordell_bound_6 g r ε B ↔ height_approximation_condition_2 g r ε B

def LaurentExponentData : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → SmoothCurve_1 F), n ≤ Nat.card ι ∧ ∀ (C' : SmoothCurve_1 F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.uniform_curve_point_bound (C j)

end w_arith.SmoothCurve_1
