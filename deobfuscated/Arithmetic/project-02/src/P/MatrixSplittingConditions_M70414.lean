import P.IntegralDifferentialBasis_M80946

noncomputable section
namespace w_arith.SmoothCurve_1
open CategoryTheory AlgebraicGeometry Module NumberField Height

def relative_function_field_condition {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ is_unit_at y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ localRing_1 z ∧ (is_unit_at z (s / c z ^ m) → z ∈ O)

structure EtaleMarkedSchemeFamily : Type 1 extends SchemeFamilyOverRationals where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  exists_local_hypersurface_presentation : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, is_unit_at w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.MatrixSplittingConditions {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurve_1 E
  p : C.X ⟶ P.C.X
  x : C.FieldValuedPoint
  y : Fin n → C.FieldValuedPoint
  change : is_curve_cover p
  point : p x.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).exists_balanced_affine_rescaling

def sharp_mordell_reduction (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.MatrixSplittingConditions E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.MatrixSplittingConditions E n) S,
    finrank ℚ F ≤ d → P.C.prime_matrix_condition_of_siegel_geometry = g → P.uniform_mordell_bound_1 S → Q σ S

namespace EtaleMarkedSchemeFamily
attribute [instance] closed etale
variable (Φ : EtaleMarkedSchemeFamily)

def log_abs_eq_neg_weight_mul_ord (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def relative_scheme_condition_1 (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve_1 K) (x : C.FieldValuedPoint) (y : Fin n → C.FieldValuedPoint),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).exists_balanced_affine_rescaling ∈ Set.range Φ.z}.Finite

def function_field_height_condition_1 {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := sharp_mordell_reduction g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → rational_functions_take_values (σ.x.1 ≫ i) s a → rational_functions_take_values (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end EtaleMarkedSchemeFamily

def sharp_mordell_two_parameter_condition (g n : ℕ) : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord → Φ.relative_scheme_condition_1 n → 0 < k →
    BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.function_field_height_condition_1 s r k g n d ε B

def spectral_sharp_mordell_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.MatrixSplittingConditions E n → n = P.residue_degree_eq_finrank_of_surjective) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.MatrixSplittingConditions E' P.residue_degree_eq_finrank_of_surjective)

def marked_curve_family_with_prescribed_values : Prop := ∃ (Φ : EtaleMarkedSchemeFamily) (s : Fin 2 → Φ.X.functionField), relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord ∧
  Φ.relative_scheme_condition_1 3 ∧ BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.MatrixSplittingConditions ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.prime_matrix_condition_of_siegel_geometry = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      rational_functions_take_values (σ.x.1 ≫ i) s ![a, 1]

def sharp_mordell_degree_bound (g n d : ℕ) (ε B : ℝ) : Prop := sharp_mordell_reduction g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  point_height_condition σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def curve_point_height_bound {E : Type} [Field E] [NumberField E] {C : SmoothCurve_1 E} (Y : Set C.FieldValuedPoint) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    QuadraticAlgebraPresentation n z G ∧ Transcendental E' (z 0) ∧ bivariate_height_1 G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ localRing_1 y.exists_balanced_affine_rescaling) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def sharp_mordell_bound_by_genus_and_degree (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), sharp_mordell_reduction g n d fun {F E} _ _ _ _ _ _ σ S =>
  curve_point_height_bound (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def sharp_height_bound_1 : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, sharp_mordell_degree_bound g n d ε B) → sharp_mordell_bound_by_genus_and_degree g n →
  sharp_mordell_two_parameter_condition g n

def laurent_subalgebra_height_growth : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → uniform_height_estimate g n d ε B → sharp_mordell_degree_bound g n d ε (B + 4 * d)

def sharp_point_bound : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), sharp_mordell_rank_bound n d (1 + ε) (1 + ε) B → sharp_mordell_degree_bound 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, sharp_mordell_rank_bound n d 2 2 B) → sharp_mordell_bound_by_genus_and_degree 0 n)

def sharp_mordell_of_uniform_height : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, uniform_height_estimate 1 n d 1 B) → sharp_mordell_bound_by_genus_and_degree 1 n

def sharp_mordell_conjecture_3 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F) S, finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, QuadraticAlgebraPresentation n z G ∧ Irreducible G ∧ bivariate_height_1 G ≤ bound S A A A

def number_field_polynomial_condition_25 : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : SmoothCurve_1 (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.prime_matrix_condition_of_siegel_geometry → QuadraticAlgebraPresentation n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (bivariate_height_1 G + Real.log |(discr E : ℝ)| + 1)

def sharp_mordell_bound_of_conjecture : Prop := ∀ g n : ℕ, 2 ≤ g → sharp_mordell_conjecture_3 g → number_field_polynomial_condition_25 → sharp_mordell_bound_by_genus_and_degree g n

def sharp_mordell_conjecture_11 : Prop := ∃ Φ : SchemeFamilyOverRationals, coordinate_pair_condition Φ.π Φ.c ∧ relative_scheme_condition_1 Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), BoundedIntegralFrame Φ.c s r 1

end w_arith.SmoothCurve_1
