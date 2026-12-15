import P.PairedIntegralsEqDiagonal_M76473

noncomputable section
namespace w_arith.SmoothCurve_1
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def auxiliary_polynomial_transform {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def relative_derivation_condition_1 (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (auxiliary_polynomial_transform P.relation p)

def mordell_derivation_hypothesis (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def is_unit_at (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing_1 y ∧ f⁻¹ ∈ localRing_1 y

def has_rational_function_value {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def IntegralDifferentialBasis {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ localRing_1 y) ∧ ∃ i, is_unit_at y (u * s i)

def rational_functions_take_values {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, has_rational_function_value p (u * s i) (a i)

def coordinate_pair_condition (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ localRing_1 z) ∧ is_unit_at y (s / c y ^ m)

def BoundedIntegralFrame {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, IntegralDifferentialBasis y s u ∧ IntegralDifferentialBasis y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def regular_differential_on (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure SchemeFamilyOverRationals : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [is_proper_spec_map_rat : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  exists_chart_for_parameter_fiber : ∀ y, ∃ U e, y ∈ U ∧ regular_differential_on π U (e • θ) ∧ ∀ z ∈ U, is_unit_at z (e / c z)

def relative_scheme_condition_1 {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve_1 K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace SchemeFamilyOverRationals
attribute [instance] integral proper is_proper_spec_map_rat connected
variable (Φ : SchemeFamilyOverRationals) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def function_field_height_condition_1 (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X) (x' : C'.FieldValuedPoint) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S → is_curve_cover p →
  p x'.exists_balanced_affine_rescaling = x.exists_balanced_affine_rescaling → IsPullback i C'.hom Φ.π t → rational_functions_take_values (x'.1 ≫ i) s a → rational_functions_take_values (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end SchemeFamilyOverRationals

def sharp_mordell_bound_2 (g : ℕ) : Prop := ∀ (Φ : SchemeFamilyOverRationals) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), coordinate_pair_condition Φ.π Φ.c → relative_scheme_condition_1 Φ.π → 0 < k →
    BoundedIntegralFrame Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.function_field_height_condition_1 s r k g d ε B

def rational_values_unique_up_to_unit : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, rational_functions_take_values p s a) ↔ ∃ u, IntegralDifferentialBasis (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', rational_functions_take_values p s a → rational_functions_take_values p s a' → ∃ l : Lˣ, a' = l • a

def sharp_mordell_conjecture_1 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (auxiliary_polynomial_transform P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, relative_derivation_condition_1 δ → relative_derivation_condition_1 δ' → ∃ a : B, δ' = a • δ

abbrev plane_curve_algebra {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def geometric_inequality_condition : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (plane_curve_algebra f) (plane_curve_algebra f), relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (plane_curve_algebra f) (plane_curve_algebra f), relative_derivation_condition_1 δ ∧ ¬ mordell_derivation_hypothesis δ

def mordell_family_pullback_with_integral_frame : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), 0 < C.prime_matrix_condition_of_siegel_geometry →
  ∃ (Φ : SchemeFamilyOverRationals) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    coordinate_pair_condition Φ.π Φ.c ∧ relative_scheme_condition_1 Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ BoundedIntegralFrame Φ.c s ![1] k

def QuadraticAlgebraPresentation {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def bivariate_height_1 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def sharp_mordell_conjecture_for_genus (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F)
  S, finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    QuadraticAlgebraPresentation n z G ∧ bivariate_height_1 G ≤ bound S A A A

def sharp_mordell_bound_4 : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, sharp_mordell_bound_with_three_real_params g 0 d (1 + ε) (1 + ε) B) →
  sharp_mordell_conjecture_for_genus g → sharp_mordell_bound_2 g

end w_arith.SmoothCurve_1
