import P.ModelLiftingPrinciples_M65371
import P.WeightedLevelRepresentation_M43151

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open w_arith.PolynomialLinearAlgebra_1.Field (regular_at_laurent_place valuation_derivation_criterion_1)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def subalgebra_valuation_subring_family_condition (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def SublatticeShiftAndTailConditions (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def valuation_dominates_local_ring [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def local_height_condition_on_valuation_subring (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ rational_bivariate_degree_condition κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def laurent_embedding_bound (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  local_height_condition_on_valuation_subring g w φ ∧ regular_at_laurent_place j φ.1 ∧ (j φ.1).order < 0

def laurent_place_condition (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), laurent_embedding_bound g w j φ ∧ subalgebra_valuation_subring_family_condition (exists_seq_lift_with_algebraic_extension O φ.1) T

end

def valuations_centered_on {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = localRing_1 y}

def local_expansion_principle (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    rational_bivariate_degree_condition F K g → (∃ t, (j t).order = 1) → P g w O j

structure DistinguishedValuationData {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  inertia_action_of_finite_order : SublatticeShiftAndTailConditions M.exists_curve_derivation_bound (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : AffineDedekindModel (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.extended_coordinate_values Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ AffineDedekindModel B'

def bounded_sum_absolute_value_extension_condition : Prop := valuation_derivation_criterion_1 fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), regular_at_laurent_place j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ exists_seq_lift_with_algebraic_extension k y ↔ regular_at_laurent_place j f

def rational_generator_simple_pole : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → rational_bivariate_degree_condition k K 0 ∧ exists_seq_lift_with_algebraic_extension k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, rational_bivariate_degree_condition k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → regular_at_laurent_place j u ∧ (j u).order = -1

def ThetaRelationEmbedding : Prop := local_expansion_principle fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), local_height_condition_on_valuation_subring g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), Genus_1.has_unit_multiplier μ Φ ∧
    (∀ f, regular_at_laurent_place j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, regular_at_laurent_place j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → laurent_embedding_bound g w.1 j f)

def smooth_algebra_and_finite_integral_closure : Prop := local_expansion_principle fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), local_height_condition_on_valuation_subring g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (exists_seq_lift_with_algebraic_extension O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def number_field_absolute_height_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), laurent_embedding_bound g w.1 j φ →
  (∀ f, f ∈ exists_seq_lift_with_algebraic_extension O φ.1 ↔ regular_at_laurent_place j f ∧ f ∈ V) ∧ Algebra.adjoin F (exists_seq_lift_with_algebraic_extension O φ.1 : Set K) = exists_seq_lift_with_algebraic_extension F φ.1 ∧
    (∀ f ∈ exists_seq_lift_with_algebraic_extension F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ exists_seq_lift_with_algebraic_extension O φ.1) ∧
      ∃ s : exists_seq_lift_with_algebraic_extension O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def bounded_sum_finite_place_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), local_height_condition_on_valuation_subring g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ exists_seq_lift_with_algebraic_extension O φ.1} = exists_seq_lift_with_algebraic_extension κ (ρ φ)

def exists_dominated_compatible_valued_derivations : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (W : ValuationSubring M.K), valuation_dominates_local_ring M.O W →
  ∃ Q A, CompatibleValuedDerivations Γ Q A ∧ Dominates_1 W (A : Set M.K)

def local_absolute_value_condition_8 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) Q A (T : Set (ValuationSubring M.K)), CompatibleValuedDerivations Γ Q A →
  SublatticeShiftAndTailConditions M.exists_curve_derivation_bound T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def global_absolute_value_condition_4 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) P₀ T B, DistinguishedValuationData Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, valuation_dominates_local_ring M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, CompatibleValuedDerivations Γ Q A →
    Dominates_1 W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def simultaneous_valuation_approximation_1 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) P₀ T B, DistinguishedValuationData Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, valuation_dominates_local_ring M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, valuation_dominates_local_ring M.O W → W.valuation (y - b) < 1

def global_height_estimate : Prop := local_algebra_condition fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def finite_place_extension_condition : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) P₀ T B, DistinguishedValuationData Γ P₀ T B → subalgebra_valuation_subring_family_condition B T

def finite_place_reduction_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), SmoothValuationAtlas 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → SublatticeShiftAndTailConditions 𝒜 (insert P₀ T) → laurent_place_condition g w.1 O j T

def finite_place_integrality_condition : Prop := local_expansion_principle fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regular_away_from_pole_algebra j)), (∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    laurent_place_condition g w.1 O j T → ideal_absolute_value_condition_1 g I w.1

def finite_place_coordinate_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : regular_away_from_pole_algebra j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)), local_series_growth g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    laurent_embedding_bound g w.1 j φ ∧ ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def finite_place_series_condition : Prop := local_expansion_principle fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regular_away_from_pole_algebra j)), (∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    ideal_absolute_value_condition_1 g I w.1 → laurent_place_condition g w.1 O j T

def adjoin_root_unramified_iff_discr_unit : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def finite_place_coefficient_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ laurent_embedding_bound g w.1 j φ ∧ exists_seq_lift_with_algebraic_extension O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), laurent_embedding_bound g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ exists_seq_lift_with_algebraic_extension O φ.1 = Algebra.adjoin O {y}

def finite_place_expansion_condition : Prop := local_expansion_principle fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (laurent_place_condition g w.1 O j T ↔ iterated_derivative_bound f w)

def witt_growth_condition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = localRing_1 y → (∀ f, regular_at_point y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def bounded_sum_finite_place_bound_condition : Prop := differential_system_condition_3 fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) ∧ ∀ y, e '' localRing_1 (i y) = localRing_1 y

def finite_place_compatibility_condition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (constants_1 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    SmoothValuationAtlas 𝒜 ∧ SublatticeShiftAndTailConditions 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing_1 y}

def finite_place_uniformity_condition : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F) (O : ValuationSubring F)
  (φ : C.field) (G : ReciprocalAffineCharts O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (exists_seq_lift_with_algebraic_extension O φ).val.toRingHom ≫ G.a

def finite_place_pair_condition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (O : ValuationSubring F) (φ : C.field)
  (G : ReciprocalAffineCharts O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (exists_seq_lift_with_algebraic_extension O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = localRing_1 y →
    (∀ p : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def finite_place_embedding_condition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ReciprocalAffineCharts R φ)
  (J : Ideal (exists_seq_lift_with_algebraic_extension R φ)) (s : exists_seq_lift_with_algebraic_extension R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (exists_seq_lift_with_algebraic_extension R φ ⧸ J) →
  Algebra.Etale R (exists_seq_lift_with_algebraic_extension R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (exists_seq_lift_with_algebraic_extension R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (exists_seq_lift_with_algebraic_extension R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def pair_local_series_condition (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → is_local_expansion P.x j → Q P w O j

def finite_place_specialization_condition : Prop := pair_local_series_condition fun P w O j => P.prime_field_compatibility O → laurent_place_condition P.C.prime_matrix_condition_of_siegel_geometry w.1 O j (valuations_centered_on (P.Δ : Set P.C.X))

def prime_field_compatibility_of_laurent_place : Prop := pair_local_series_condition fun P w O j => laurent_place_condition P.C.prime_matrix_condition_of_siegel_geometry w.1 O j (valuations_centered_on (P.Δ : Set P.C.X)) → P.prime_field_compatibility O

end w_arith.SmoothCurve_1
