import P.WittLiftCompatibility_M51688
import P.AffineRatioCover_M57796
import P.ComplexUniformization_M01729

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Eff_100 AlgebraicGeometry Matrix Height Module NumberField

structure AbelianUniformizationData {K : Equ_100} (A : Abe_100 K) (σ : K →+* ℂ) (g k N m : ℕ) where
  exists_chart_for_parameter_fiber : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, exists_chart_for_parameter_fiber)
  exp : (Fin g → ℂ) →+ WittCoordinateLift A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  exists_curve_derivation_bound : AffineRatioCover A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  exp_parameter_spec : AbelianUniformizationCondition parameter exp
  exi_130 : Adj_101 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ period_subgroup_locus Ω
  exponent : ∀ v ∈ period_subgroup_locus Ω, k • exp (linear *ᵥ v) = 0
  analytic_ball_subalgebra : ∀ l, DifferentiablePointGerm Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ eve_101 Ω x) = 0 → trdeg_of_independent_coordinate_polynomials (N ^ 2 : ℕ) x (form l) = form l
  integral_solution_of_inverse_matrices : ∀ b, (fun x => exi_109 N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  exists_derivation_test_family : ∀ x, exists_curve_derivation_bound.represents_in_ratio_cover (exp (linear *ᵥ eve_101 Ω x)).derivation_compatibility_of_realizations (form · x)

def number_field_sequence_condition {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def integer_predicate_bound (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) σ m
  (X : AbelianUniformizationData A σ g k N m) (P : WittCoordinateLift A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → witt_lift_compatibility P → (∀ j, X.exists_curve_derivation_bound.represents_in_ratio_cover (j • P).derivation_compatibility_of_realizations (z j)) → number_field_sequence_condition z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    is_etale_polynomial_presentation i y (theta_coefficient N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def uniform_curve_bound (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * matrix_dimension_bound_1 g ≤ N ∧ 16 ∣ N

def arithmetic_geometry_condition_23 : Prop :=
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ g k N n, uniform_curve_bound g N → ∃ c, integer_predicate_bound g k N n c (·.natAbs ≤ n)) ∧
  (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → uniform_curve_bound g N →
    integer_predicate_bound g k N n (c n) (·.natAbs ≤ n)) ∧
  (NumberFieldPolynomials_2.number_field_polynomial_relation_1 → ∀ g k N d, uniform_curve_bound g N → ∃ c, integer_predicate_bound g k N d c fun _ => True)

def arithmetic_geometry_condition_6 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ) g (F : Com_100 A e g) χ E
  k N, equivariant_character_condition χ → IsPolarizationOfExponent F.complex E k → k ≠ 0 → (∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (AbelianUniformizationData A (e.comp (algebraMap K Alg_100)) g k N m)

def number_field_geometry_condition : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) σ g k N m (X : AbelianUniformizationData A σ g k N m)
  (P : WittCoordinateLift A (RingHom.id K)), N ≠ 0 → 16 ∣ N → witt_lift_compatibility P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.exists_curve_derivation_bound.represents_in_ratio_cover (j • P).derivation_compatibility_of_realizations (z j)) ∧ ∃ η, number_field_sequence_condition z η

def arithmetic_variety_condition_5 : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : Equ_100) (_ : NumberField K) (A : Abe_100 K) (σ : _) (m : ℕ)
  (_ : AbelianUniformizationData A σ 1 1 N m) (P : WittCoordinateLift A (RingHom.id K)), witt_lift_compatibility P

end NumberFieldEmbeddings_1
