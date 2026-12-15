import P.IntegralDifferentialBasis_M80946

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open scoped ENNReal NNReal TensorProduct

def AnalyticGroupCoordinatesAtOne {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ relative_derivation_condition_1 d ∧ mordell_derivation_hypothesis d

section
variable {E : Type} [Field E] (C : SmoothCurve_1 E)

def exists_algebraically_closed_lift {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure IntegralProjectiveFamily {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ AnalyticGroupCoordinatesAtOne f U δ

def relative_derivation_pair_condition {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, AnalyticGroupCoordinatesAtOne f U δ ∧ ∀ a, D E C.field (exists_algebraically_closed_lift C i U h a) = exists_algebraically_closed_lift C i U h (δ a) • ϑ

def ValuationPatchCover {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IntegralProjectiveFamily C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, relative_derivation_pair_condition C f i U h ϑ → ∃ a, ω = exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def finite_monomial_family_bound (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    has_value_at q.1 t T ∧ ∀ j, has_value_at q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def archimedean_section_weight (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, finite_monomial_family_bound C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def integral_differential_tensor_lattice : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : relative_derivation_pair_condition C f i U h ϑ), .span (𝓞 E) (.range fun a => exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E m ϑ)

structure IntegralDifferentialBasis {n : ℕ} (ξ : Fin n → integral_differential_tensor_lattice C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (integral_differential_tensor_lattice C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • exists_joint_modular_model E m (D E _ t)

end

def module_tuple_bound (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def differential_tensor_weight {E : Type} [Field E] [NumberField E] (C : SmoothCurve_1 E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → integral_differential_tensor_lattice C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (module_tuple_bound (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (archimedean_section_weight C a σ m s t).toReal

def differential_system_condition_3 (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurve_1 E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve_1 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IntegralProjectiveFamily C f i → 0 < m →
    P C f i m

def bogomolov_miyaoka_yau_condition_1 : Prop := differential_system_condition_3 fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, AnalyticGroupCoordinatesAtOne f U δ → U ≠ ⊥ → ∃ h, Function.Injective (exists_algebraically_closed_lift C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (exists_algebraically_closed_lift C i U h a) = exists_algebraically_closed_lift C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ integral_differential_tensor_lattice C f i m ↔ ∀ U h ϑ, relative_derivation_pair_condition C f i U h ϑ → ∃ a, ω = exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E m ϑ) ∧
  (∀ ω, ω ∈ integral_differential_tensor_lattice C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ relative_derivation_pair_condition C f i U h ϑ ∧ ω = exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E m ϑ) ∧
  Module.Finite (𝓞 E) (integral_differential_tensor_lattice C f i m) ∧ Submodule.span E (integral_differential_tensor_lattice C f i m : Set _) = C.tensor_differentials ∅ m

def tripotent_bogomolov_miyaoka_yau_condition : Prop := differential_system_condition_3 fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → integral_differential_tensor_lattice C f i m) (s : Fin n → C.field), IntegralDifferentialBasis C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → integral_differential_tensor_lattice C f i m) s t (a : ℝ≥0), IntegralDifferentialBasis C f i m ξ s t → 0 < a →
    module_tuple_bound (𝓞 E) ξ ≠ 0 ∧ module_tuple_bound (𝓞 E) ξ = Nat.card (integral_differential_tensor_lattice C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < archimedean_section_weight C a σ m s t ∧ archimedean_section_weight C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < finite_monomial_family_bound C a σ m s t c ∧ finite_monomial_family_bound C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), finite_monomial_family_bound C a σ m s t (fun j => σ (c j)) = a * C.paired_integrals_eq_diagonal σ m (∑ j, c j • s j) t) ∧
    ∀ (coordinate_values : Fin n → integral_differential_tensor_lattice C f i m) s' t', IntegralDifferentialBasis C f i m coordinate_values s' t' →
      differential_tensor_weight C 1 coordinate_values s' t' = differential_tensor_weight C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev principal_algebra {A : Type} [CommRing A] (b : A) : Type := plane_curve_algebra (.X 0 * .X 1 - .C b)

def section_condition_at {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (principal_algebra b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def point_multiplicity_condition (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ section_condition_at f y (π ^ m)

def marked_geometric_fiber [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ point_multiplicity_condition f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def geometric_inequality_condition : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve_1 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IntegralProjectiveFamily C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, point_multiplicity_condition f (f y).asIdeal y m) ∧
      ∀ m, point_multiplicity_condition f (f y).asIdeal y m → 0 < m ∧ (∀ m', point_multiplicity_condition f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → section_condition_at f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, marked_geometric_fiber f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev Local_1 : Type := (l.valuation F).valuationSubring

def exists_fixed_tripotent_of_idempotent : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local_1 l))) (i : C.X ⟶ 𝒳) (_ : IntegralProjectiveFamily C f i),
  ENat.card (marked_geometric_fiber f (IsLocalRing.maximalIdeal _))

def lie_representation_of_adjoint_generation (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def local_component_lifting : ℝ := sInf (insert (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local_1 l)))
  (i : C.X ⟶ 𝒳), IntegralProjectiveFamily C f i ∧ r = lie_representation_of_adjoint_generation C.prime_matrix_condition_of_siegel_geometry (∑ᶠ q : marked_geometric_fiber f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def bogomolov_miyaoka_yau_bound_1 (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local_1 l))) (i : C.X ⟶ 𝒳),
  ValuationPatchCover C f i ∧ ∀ q : marked_geometric_fiber f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def arithmetic_scheme_invariant {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : marked_geometric_fiber f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
