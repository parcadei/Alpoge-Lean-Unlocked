import P.Space_M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

variable {N n : ℕ}

def prime_factors_at_chart (G : MvPolynomial (Fin N) ℂ) (y : Space_1 N) : Space_1 N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  order_2 : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + order_2 = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : Space_1 N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin order_2 → Fin count,
    LinearIndependent ℂ (fun a => prime_factors_at_chart (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def sum_100 {k : ℕ} (B : Fin k → Space_1 N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def measurable_fiber_integral_sum (y V : Space_1 N) : ℝ := (exists_bounded_radical_certificate y * exists_bounded_radical_certificate V - ‖star y ⬝ᵥ V‖ ^ 2) / exists_bounded_radical_certificate y ^ 2

def exists_hermitian_quadratic_potential {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : Space_1 k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def field_point_condition (φ : Space_1 N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def lattice_weight_sum (X : ℂ → Space_1 N) : ℝ := ∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)

def box_approximation_bound (δ : ℝ) (φ : Space_1 N → ℝ) (y : Space_1 N) (B : Fin (n + 1) → Space_1 N) : ℝ :=
  (1 + δ) * Real.log (sum_100 B) - (n + 1 - δ) * Real.log (exists_bounded_radical_certificate y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def IsMeromorphicUnitAtCusp (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def analytic_growth_bound (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def homogeneous_system_of_integral_extension : Set (Space_1 N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def HomogeneousOppositeMap (y V : Space_1 N) : Prop := ∀ j, prime_factors_at_chart (C.eqn j) y ⬝ᵥ V = 0

def IntegralDifferentialBasis (y : Space_1 N) (B : Fin (n + 1) → Space_1 N) : Prop :=
  y ∈ C.homogeneous_system_of_integral_extension ∧ (∀ a, C.HomogeneousOppositeMap y (B a)) ∧ LinearIndependent ℂ B

def IntegralValuationPresentation (K : Space_1 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.homogeneous_system_of_integral_extension ∧
  (∀ y ∈ C.homogeneous_system_of_integral_extension, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (B t)) →
      mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (B t))) z 1 = exists_hermitian_quadratic_potential (Matrix.of (K (X z))) (deriv X z)

def local_series_growth (X : ℂ → Space_1 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension

def analytic_growth_at_point (x : Space_1 N) (D : ℝ) : Prop := ∀ X, C.local_series_growth X → X 0 = x → measurable_fiber_integral_sum x (deriv X 0) ≤ D

def integer_parameter_condition (δ : ℝ) (x : Space_1 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (B z)) →
    box_approximation_bound δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => box_approximation_bound δ 0 (X z) (B z)) 0 1

def rational_derivation_coordinate_condition_1 (X : ℂ → Space_1 N) (B : ℂ → Fin n → Space_1 N) (L : ℂ → Fin (n + 1) → Space_1 N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N) b = if a = b then 1 else 0

def analytic_frame_condition (T : ℝ) (X : ℂ → Space_1 N) (B : ℂ → Fin n → Space_1 N) (L : ℂ → Fin (n + 1) → Space_1 N) : Prop :=
  C.rational_derivation_coordinate_condition_1 X B L ∧ analytic_growth_bound T X ∧ analytic_growth_bound T B ∧ analytic_growth_bound T L

def SmoothHomogeneousFamily (ρ T : ℝ) (X V : ℂ → Space_1 N) (Y : ℂ → ℂ → Space_1 N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.homogeneous_system_of_integral_extension) ∧
  ∃ (W : ℂ → Space_1 N) (R : ℂ → ℂ → Space_1 N), analytic_growth_bound T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, analytic_growth_bound T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure ConeMatrixWitness (N n : ℕ) extends Cone N n where
  pow_dvd_of_mem_sup_span : Space_1 N → Fin N → Fin N → ℂ
  left_integral_valuation_presentation : toCone.IntegralValuationPresentation pow_dvd_of_mem_sup_span

namespace ConeMatrixWitness
variable (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ)

def gram_form_eq_quadratic_of_sum (y V : Space_1 N) : ℝ :=
  (1 + δ) * exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V - (n + 1 - δ) * measurable_fiber_integral_sum y V + mem_weight_subgroup_of_block_diagonal φ y V

def effective_mordell_bound (y : Space_1 N) : Prop := ∃ V : Fin n → Space_1 N, C.IntegralDifferentialBasis y (Fin.cons y V) ∧
  ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (V j) < n ∧ Real.exp (-φ y) * exists_bounded_radical_certificate y ^ (n + 1) < sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N)

def field_point_and_mordell_bounds : Prop := field_point_condition φ ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, C.effective_mordell_bound δ φ y

def specialize_arithmetic_bound (y : Space_1 N) : ℝ := sInf {a | ∃ ψ, C.field_point_and_mordell_bounds δ ψ ∧ ψ y = a}

def complex_curve_bound (X : ℂ → Space_1 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)

def local_exponent_sum_sub_correction (ε : ℝ) (X : ℂ → Space_1 N) : ℝ := measurable_fiber_integral_sum (X 0) (deriv X 0) - C.complex_curve_bound δ φ X - ε * lattice_weight_sum X

def BoundedAdjointLattice (x : Space_1 N) (X : ℂ → Space_1 N) : Prop := C.local_series_growth X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1)

def analytic_curve_approximation (ε : ℝ) (x : Space_1 N) (X : ℂ → Space_1 N) : Prop :=
  C.BoundedAdjointLattice x X ∧ ∀ Y, C.BoundedAdjointLattice x Y → C.local_exponent_sum_sub_correction δ φ ε Y ≤ C.local_exponent_sum_sub_correction δ φ ε X

def polynomial_cocycle_condition {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, exists_bounded_radical_certificate y = 1 →
    (∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.HomogeneousOppositeMap y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → Space_1 N, C.IntegralDifferentialBasis y (Fin.cons y b) →
      (∀ ξ : Space_1 N, ξ ⬝ᵥ y = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ b j) =
        exists_hermitian_quadratic_potential (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ sum_100 (Fin.cons y b : Fin (n + 1) → Space_1 N)

end ConeMatrixWitness

end w_arith.Hyperbolic_1
