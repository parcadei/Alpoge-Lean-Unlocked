import P.ExistsFixedTripotentOfIdempotent_M50522
import P.RationalUltrascale_M19765

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure CurveArithmeticHypotheses : Prop where
  differential_membership_iff : CMFieldProperties_1
  centre : SmoothCurve_1.valuation_tuple_compatibility
  sections : SmoothCurve_1.affine_chart_data
  dedekind_domain_data : valuative_scheme_condition
  number_field_condition_8 : absolute_value_comparison_3
  absolute_value_condition_10 : archimedean_bound_condition_3
  powers : valuation_extension_condition_2
  valuation_condition_8 : nonarchimedean_bound_condition_2
  valuation_growth_of_transcendental : torus_action_condition
  standard : dedekind_local_condition_1
  dedekind_domain_condition_17 : dedekind_global_condition_1
  algebra_condition : function_field_base_change_degree
  rank : witt_homogeneous_certificate.polynomial_map_family_condition
  cramer : witt_homogeneous_certificate.linear_system_solution_quot_size_bound
  ideal_submodule_certificate : witt_homogeneous_certificate.number_field_absolute_value_bound_3
  exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily
  pointwise_stabilizer_1 : GeometricReductionHypotheses
  branch : SmoothCurve_1.PolynomialIdentityWitness
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  algebra_condition_13 : absolute_height_hypothesis_3
  witt_absolute_value_condition : witt_homogeneous_certificate.number_field_absolute_bound_1
  embed : witt_homogeneous_certificate.intermediate_field_embeds_complex
  witt_prime_ideal_condition : witt_homogeneous_certificate.number_field_height_condition
  ring_algebra_condition_3 : sharp_mordell_conjecture_1
  SchemeConstruction : witt_homogeneous_certificate.number_field_valuation_condition_4
  dual_integrality_2 : witt_homogeneous_certificate.ded_100
  witt_scheme_condition : witt_homogeneous_certificate.ultrascale_valuation_condition
  restrict : witt_homogeneous_certificate.absolute_value_valuation_compatibility
  integral_polynomial_value : witt_homogeneous_certificate.ultrascale_arithmetic_valuation_condition
  witt_field_condition_1 : witt_homogeneous_certificate.affine_open_dedekind_model

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def embedding_error (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def exists_ball_differentiable_scaled_chart (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def norm_bound (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure InvariantBoundaryPotential (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def derivation_predicate_condition (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := number_field_extension_predicate_condition fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def derivation_extension_principle (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := derivation_predicate_condition fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def curve_model_principle (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : SmoothCurve_1 E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : SmoothCurve_1 E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    IntegralProjectiveFamily C f i → P C f i

def Integral : Prop := curve_model_principle fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (constants_1 f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = exists_algebraically_closed_lift C i U h a) ∧ (∀ x φ, e φ ∈ localRing_1 x ↔ φ ∈ localRing_1 (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def SeparatingFormFamily : Prop := curve_model_principle fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, SmoothCurve_1.Over A W → ∃ j, ∀ h a, exists_algebraically_closed_lift C i (U (y j)) h a ∈ W

def IntegralPoints_1 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → finite_monomial_family_bound C a σ m s t c = a * embedding_error σ m s t c

def valuation_subrings_as_unit_balls : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ exists_ball_differentiable_scaled_chart v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, exists_ball_differentiable_scaled_chart v = O

def arithmetic_chart_valuation_condition : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def sta_100 : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (exists_ball_differentiable_scaled_chart v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (exists_ball_differentiable_scaled_chart v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def gram_form_cons_vanishing : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    module_tuple_bound (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def ideal_factorization_condition_13 : Prop := derivation_predicate_condition fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  SmoothCurve_1.Over E W → φ • exists_joint_modular_model E m (D E K t) ∈ differential_tensor_span E m (W : Set K)) → embedding_pair_size σ m φ t < ⊤

def analytic_regularity_hypothesis_2 : Prop := derivation_predicate_condition fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embedding_error σ m s t (fun j => σ (c j)) = embedding_pair_size σ m (∑ j, c j • s j) t) ∧
  (∀ c, embedding_error (ComplexEmbedding.conjugate σ) m s t (star c) = embedding_error σ m s t c) ∧
    (LinearIndependent E s → (∀ j, embedding_pair_size σ m (s j) t < ⊤) → InvariantBoundaryPotential m (embedding_error σ m s t))

def prime_divisor_bound : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → InvariantBoundaryPotential m N → 0 < norm_bound m N ∧ norm_bound m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → norm_bound m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * norm_bound m N) ∧
  norm_bound m (fun c => N (star c)) = norm_bound m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (norm_bound m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (norm_bound m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def Bounded_1 : Prop := number_field_extension_predicate_condition fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, SmoothCurve_1.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def ideal_element_condition_2 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : principal_algebra b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def local_expansion_principle (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → mordell_derivation_hypothesis δ → P A δ q

def ideal_height_condition_5 : Prop := local_expansion_principle fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → ideal_element_condition_2 q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def atlas_exponent_condition : Prop := local_expansion_principle fun A {_ B} _ _ _ _ _ δ q => relative_derivation_condition_1 δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, ideal_element_condition_2 q (π ^ m)

def dedekind_norm_condition_4 : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (section_condition_at f y b ↔ ideal_element_condition_2 (hU.primeIdealOf y).asIdeal b)

def elimination_derivative_condition : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), regular_differential_on f U θ →
  regular_differential_on f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, is_unit_at y c ∧ θ = c • θ'

def dedekind_ideal_condition_6 : Prop := curve_model_principle fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, AnalyticGroupCoordinatesAtOne f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def FieldPointFunctor : Prop := curve_model_principle fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), witt_homogeneous_certificate.combine_projector_height_bounds o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (witt_homogeneous_certificate.combine_projector_height_bounds p)).hom.FormallySmooth} ↪
    marked_geometric_fiber f P.asIdeal, ∀ p, witt_homogeneous_certificate.combine_projector_height_bounds (e p).1.1 = witt_homogeneous_certificate.combine_projector_height_bounds p.1

def exists_normalized_local_denominator : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), ValuationPatchCover C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (Local_1 l))) (j : C.X ⟶ 𝒴)
      (e : marked_geometric_fiber f l.asIdeal ↪ marked_geometric_fiber g (IsLocalRing.maximalIdeal _)), ValuationPatchCover C g j ∧ ∀ q, (e q).1.2 = q.1.2

def dedekind_arithmetic_condition_78 : Prop := valuation_subrings_as_unit_balls
def binary_rational_region_reduction : Prop := CurveArithmeticHypotheses → valuation_subrings_as_unit_balls → arithmetic_chart_valuation_condition
def standard_monomial_index_condition : Prop := valuation_subrings_as_unit_balls → sta_100
def field_characteristic_condition : Prop := valuation_subrings_as_unit_balls → sta_100 → gram_form_cons_vanishing
def ideal_height_condition_10 : Prop := CurveArithmeticHypotheses → Bounded_1
def arithmetic_divisor_condition_2 : Prop := prime_divisor_bound
def number_field_ideal_condition_30 : Prop := CurveArithmeticHypotheses → ideal_factorization_condition_13
def dedekind_arithmetic_condition_3 : Prop := CurveArithmeticHypotheses → analytic_regularity_hypothesis_2
def dedekind_arithmetic_condition_18 : Prop := CurveArithmeticHypotheses → IntegralPoints_1
def dedekind_field_condition_64 : Prop := dedekind_norm_condition_4
def dedekind_field_condition_104 : Prop := CurveArithmeticHypotheses → Integral → dedekind_ideal_condition_6
def core_condition_25 : Prop := CurveArithmeticHypotheses → Integral → dedekind_ideal_condition_6 → ideal_height_condition_5 → atlas_exponent_condition → dedekind_norm_condition_4 → geometric_inequality_condition
def hypersurface_chart_condition : Prop := CurveArithmeticHypotheses → Integral → geometric_inequality_condition → FieldPointFunctor
def subfield_valuation_criterion : Prop := CurveArithmeticHypotheses → Integral → dedekind_ideal_condition_6 → elimination_derivative_condition → exists_normalized_local_denominator

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
