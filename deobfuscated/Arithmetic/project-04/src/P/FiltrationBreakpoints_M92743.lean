import P.IterateUpperBound_M93700
import P.SubspaceDegree_M87475
import P.ContainsSpecialLinear_M08498
import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 Brody_1

def filtration_extension_condition : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.Wei_100 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    residue_polynomial_condition X B ((X.n * m) ^ X.n)

def FiltrationBreakpoints (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : EquivariantResidueModel M), 0 < X.n → SearchHeights_1.projective_valuation_matrix_condition X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, ArithmeticExtensions_1.Regular_1 X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def projective_valuation_of_general_type : Prop := ∀ (M : ℕ) (X : EquivariantResidueModel M), IsGeneralType_1 ℚ X.K X.n → SearchHeights_1.projective_valuation_matrix_condition X.K

def number_field_generation_condition : Prop := finite_subalgebra_cover_of_valuations → bombieri_lang_conclusion → SearchHeights_1.projective_valuation_iso_condition → projective_valuation_of_general_type

def log_height_bound_of_nonvanishing (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : EquivariantResidueModel M, 0 < X.n ∧
    X.Pol_100 (G g) ∧ Specialises_1 X.x y ∧ (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ SearchHeights_1.projective_valuation_matrix_condition X.K

def intermediate_field_degree_condition_12 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), NoEntireCurve_1 S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → SearchHeights_1.projective_valuation_matrix_condition (IntermediateField.adjoin k (Set.range y))

def intermediate_field_bound_15 : Prop := bombieri_lang_reduction → SearchHeights_1.projective_valuation_iso_condition → intermediate_field_degree_condition_12

def valued_polynomial_bound_lifting : Prop := SearchHeights_1.projective_valuation_iso_condition → SearchHeights_1.adjoin_condition_of_homogeneous_separation → intermediate_field_degree_condition_12 →
  ∀ G, log_height_bound_of_nonvanishing G → boundary_discriminant_height_bound fun g => G (g + 1)

end w_arith.ProjectiveHeights_1
