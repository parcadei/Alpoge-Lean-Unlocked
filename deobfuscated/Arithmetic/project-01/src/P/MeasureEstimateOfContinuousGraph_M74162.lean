import P.DifferentialGeneratingSystem_M97374
import P.ProjectiveMatrixDescent_M33288

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open NumberFieldEmbeddings_1 (Com_100 polynomial_map_family_condition preserves_translated_thresholds_1)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)

variable {K : Ground_1}
abbrev measure_estimate_of_continuous_graph (A : AbelianVariety_1 K) : Eff_100.Abe_100 K := ⟨A.X, A.grp, A.proper, A.integral⟩
def exists_independent_descent (s : compatible_group_actions K) : Eff_100.compatible_group_actions K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AbelianVariety_1 K} {g g' : ℕ}
def Real (e : Algebraic_1 →+* ℂ) (Φ : DifferentialGeneratingSystem A g) : Prop := ∃ F : Com_100 (measure_estimate_of_continuous_graph A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (exists_independent_descent s)) ∧
    ∀ (n : ℕ+) (m : polynomial_map_family_condition g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def represents_uniformized_map {e : Algebraic_1 →+* ℂ} (F : Com_100 (measure_estimate_of_continuous_graph A) e g) (F' : Com_100 (measure_estimate_of_continuous_graph B) e g')
    (φ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B)) (a : Matrix (polynomial_map_family_condition g') (polynomial_map_family_condition g) ℤ) : Prop :=
  ∀ P (x : polynomial_map_family_condition g → ℝ), Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((local_parameter ℝ a *ᵥ x) i : ℂ))

def dehomogenization_coeff_spec_1 : Prop := RelationTerm fun A _ => ∀ e, ∃ Φ : DifferentialGeneratingSystem A A.relative_dimension_eq_one, Real e Φ
def field_valuation_hypothesis : Prop := ∀ (K : Ground_1) [NumberField K], ∃ χ, ∀ (A : AbelianVariety_1 K) e g (Φ : DifferentialGeneratingSystem A g), Real e Φ → GeneratedDegreeBound χ Φ.L
def intermediate_field_elimination_condition_1 : Prop := RelationTerm fun A B => ∀ e g g' (F : Com_100 (measure_estimate_of_continuous_graph A) e g) (F' : Com_100 (measure_estimate_of_continuous_graph B) e g'),
  (∀ a, local_parameter ℝ a * F.complex = F'.complex * local_parameter ℝ a → ∃ φ, preserves_translated_thresholds_1 φ ∧ represents_uniformized_map F F' φ a) ∧
    ∀ φ, preserves_translated_thresholds_1 φ → ∃ a, local_parameter ℝ a * F.complex = F'.complex * local_parameter ℝ a ∧ represents_uniformized_map F F' φ a
def parametric_polynomial_field_continuity : Prop := RelationTerm fun A B => ∀ e g g' (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g'), Real e Φ → Real e Φ' → lie_subspace_compatible Φ.L Φ'.L
def geometric_field_condition_1 : Prop := RelationTerm fun A B => ∀ e g g' (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def geometric_field_hypothesis : Prop := RelationTerm fun A B => ∀ e g g' (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g') u u', Real e Φ → Real e Φ' → torus_realization_condition u → torus_realization_condition u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def geometric_field_property : Prop := RelationTerm fun {K} _ A _ => ∀ e g (Φ : DifferentialGeneratingSystem A g) R, Real e Φ → PolynomialMatrix_4.ContainsSpecialLinear_1 R → g ≤ R → ∃ k : Equ_100,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ PolynomialMatrix_4.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : ThetaLevelHypotheses k' →* compatible_group_actions K, BasedComparisonFamily e r → CompatibleLevelCorrespondences k' (Φ.L.exi_108 r)
def analytic_derivative_condition_10 : Prop := RelationTerm fun {K} _ A _ => ∀ σ, (∃ e : Algebraic_1 →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.is_period_lattice σ Λ) ∧
  ∀ e g (Φ : DifferentialGeneratingSystem A g) Λ, Real e Φ → A.is_period_lattice (e.comp (algebraMap K _)) Λ → ∃ P, Dua_100 Λ P Φ.L.j

end TorsionPoints_1
