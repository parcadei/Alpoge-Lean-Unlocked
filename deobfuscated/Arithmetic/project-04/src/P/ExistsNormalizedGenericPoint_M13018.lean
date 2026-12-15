import P.AnalyticLocalSection_M37608
import P.HomogeneousSystemOfIntegralExtension_M32130

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

def bombieri_lang_height_condition_3 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.field_point_and_mordell_bounds δ fun _ => c) ∧
  (∀ φ, C.field_point_and_mordell_bounds δ φ → ∀ᶠ δ' in 𝓝 δ, C.field_point_and_mordell_bounds δ' φ) ∧
  (∀ φ, field_point_condition φ → ∀ y ∈ C.homogeneous_system_of_integral_extension, (∀ c : ℂ, c ≠ 0 → C.effective_mordell_bound δ φ y → C.effective_mordell_bound δ φ (c • y)) ∧
    ∀ V, C.HomogeneousOppositeMap y V → C.gram_form_eq_quadratic_of_sum δ φ y V < 0 → C.effective_mordell_bound δ φ y) ∧
  ∀ φ, field_point_condition φ → ∀ S ⊆ C.homogeneous_system_of_integral_extension, IsCompact S → (∀ y ∈ S, C.effective_mordell_bound δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.HomogeneousOppositeMap y V → mem_weight_subgroup_of_block_diagonal ψ y V ≤ mem_weight_subgroup_of_block_diagonal φ y V + η * measurable_fiber_integral_sum y V) → C.effective_mordell_bound δ ψ y

def generic_point_bombieri_lang_height_bound : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : Space_1 N → ℝ), field_point_condition f → ∀ η > 0,
  ∃ g : Space_1 N → ℝ, field_point_condition g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |mem_weight_subgroup_of_block_diagonal g y V| ≤ η * measurable_fiber_integral_sum y V) ∧
    ∀ y ∈ C.homogeneous_system_of_integral_extension, f y + g y = 0 → ∃ V, C.HomogeneousOppositeMap y V ∧ fderiv ℝ (f + g) y V ≠ 0

def exists_common_minorant_with_error : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ ψ : Space_1 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.field_point_and_mordell_bounds δ φ → field_point_condition ψ → (∀ y ∈ C.homogeneous_system_of_integral_extension, ψ y ≤ φ y + η → C.effective_mordell_bound δ ψ y) →
    ∃ χ, C.field_point_and_mordell_bounds δ χ ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def bombieri_lang_height_condition_10 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (ψ : Space_1 N → ℝ) (y : Space_1 N), 0 < n →
  field_point_condition ψ → C.effective_mordell_bound δ ψ y → (∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] y, ∀ η > 0, ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ y < ψ y

def bombieri_lang_height_hypothesis : Prop := ∀ (N n : ℕ) (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n) (ψ : Space_1 n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (first_jet_vectors χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, field_point_condition φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def local_analytic_weight_condition : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (U : Set (Space_1 n)) (χ : Space_1 n → Space_1 N)
  (g : Space_1 n → ℂ) (w : Space_1 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ g t ≠ 0 ∧
    w t = box_approximation_bound δ (C.specialize_arithmetic_bound δ) (χ t) (first_jet_vectors χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ (χ s)) →
  analytic_weight_condition_2 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, weight_domain_condition (ball t r) c w

def NoEntireCurve_1 {N : ℕ} (S : Set (Space_1 N)) : Prop := ∀ f : ℂ → Space_1 N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def bounded_height_set {N : ℕ} (S : Set (Space_1 N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def Brody_1 : Prop := ∀ (N : ℕ) (S : Set (Space_1 N)), bounded_height_set S → NoEntireCurve_1 S → ∃ D, ∀ X : ℂ → Space_1 N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → measurable_fiber_integral_sum (X 0) (deriv X 0) ≤ D

def local_height_control : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (Space_1 M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), bounded_height_set S → NoEntireCurve_1 S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.homogeneous_system_of_integral_extension, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.homogeneous_system_of_integral_extension, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.analytic_growth_at_point x D

def conjugate_dual_list_criterion {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * row_100 B α)

structure ConePolynomialData {M n : ℕ} (C : Cone (M + 1) n) (Z : SeparatingFormFamily n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e)
  frame : ∀ p ∈ Z.homogeneous_system_of_integral_extension, C.IntegralDifferentialBasis (Z.tangent_minor_cross_identity (num 0) e p) fun a => Z.tangent_minor_cross_identity (num a) e p
  exists_glued_residue_data : ∀ U t, Z.evaluation_chart_condition U t → ∀ ξ ∈ U,
    first_jet_vectors (fun ζ => Z.tangent_minor_cross_identity (num 0) e (ζ, t ζ)) ξ = fun a => Z.tangent_minor_cross_identity (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
    exists_bounded_radical_certificate (Z.tangent_minor_cross_identity (num 0) e p) * sum_100 (fun a => Z.tangent_minor_cross_identity (num a) e p) ≤
      B * (‖conjugate_dual_list_criterion coeff (Z.tangent_minor_cross_identity (num 0) e p) fun a => Z.tangent_minor_cross_identity (num a) e p‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) ∧
    ‖conjugate_dual_list_criterion coeff (Z.tangent_minor_cross_identity (num 0) e p) fun a => Z.tangent_minor_cross_identity (num a) e p‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ≤
      B * (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity (num 0) e p) * sum_100 fun a => Z.tangent_minor_cross_identity (num a) e p)

def ConePolynomialData.exi_109 {M n : ℕ} {C : Cone (M + 1) n} {Z : SeparatingFormFamily n} (u : ConePolynomialData C Z) (p : Space_1 n × ℂ) :
    Space_1 (M + 1) := Z.tangent_minor_cross_identity (u.num 0) u.e p

def integer_parameter_of_product_ne_zero : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.homogeneous_system_of_integral_extension, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.homogeneous_system_of_integral_extension, y = y 0 • u.exi_109 p) →
  (∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖MvPolynomial.eval (u.exi_109 p) A‖ ^ 2 * exists_bounded_radical_certificate (u.exi_109 p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.exi_109 p) B‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ^ j) →
  ∀ p ∈ Z.homogeneous_system_of_integral_extension, MvPolynomial.eval (u.exi_109 p) (A * B) ≠ 0 → C.integer_parameter_condition δ (u.exi_109 p)

def exists_regular_weight_log_bound : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∃ D, ∀ᶠ x in 𝓝 (u.exi_109 p), C.analytic_growth_at_point x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, MvPolynomial.eval p.1 h ≠ 0 →
    C.integer_parameter_condition δ' (u.exi_109 p)) →
  ∃ (w : Space_1 n × ℂ → ℝ) (A : ℝ), Z.weight_regularity w ∧
    ∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + (1 + δ) * Real.log (1 + exists_bounded_radical_certificate p.1) - (n + 2 : ℕ) * Real.log (exists_bounded_radical_certificate (u.exi_109 p))

end w_arith.Hyperbolic_1
