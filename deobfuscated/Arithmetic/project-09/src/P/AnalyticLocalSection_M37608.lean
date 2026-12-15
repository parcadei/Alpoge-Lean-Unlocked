import P.SumPullbackEqOfBilinearFormEq_M29184

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

def row_100 {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def first_jet_vectors {n N : ℕ} (χ : Space_1 n → Space_1 N) (t : Space_1 n) : Fin (n + 1) → Space_1 N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (drop_nonpos_of_zero_direction j)

def PrimeFamilyEstimates : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → Space_1 N, (k.factorial : ℝ) * sum_100 B = exists_bounded_radical_certificate (row_100 B) ∧ (0 < sum_100 B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, sum_100 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * sum_100 B) ∧
  ∀ y : Space_1 N, y ≠ 0 → (∀ V : Fin k → Space_1 N,
      sum_100 (Fin.cons y V : Fin (k + 1) → Space_1 N) ≤ exists_bounded_radical_certificate y ^ (k + 1) * ((∑ j, measurable_fiber_integral_sum y (V j)) / k) ^ k) ∧
    ∀ V, mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate z)) y V = measurable_fiber_integral_sum y V ∧ 0 ≤ measurable_fiber_integral_sum y V ∧ measurable_fiber_integral_sum y V ≤ exists_bounded_radical_certificate V / exists_bounded_radical_certificate y ∧
      ∀ c a : ℂ, c ≠ 0 → measurable_fiber_integral_sum (c • y) (c • V + a • y) = measurable_fiber_integral_sum y V

def analytic_section_differentiability_condition : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V,
    C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.homogeneous_system_of_integral_extension, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.homogeneous_system_of_integral_extension ∧ ∀ V, C.HomogeneousOppositeMap y V → C.HomogeneousOppositeMap (c • y) V) ∧
    (∃ V : Fin n → Space_1 N, C.IntegralDifferentialBasis y (Fin.cons y V)) ∧
    (∀ B, C.IntegralDifferentialBasis y B → ∀ V, C.HomogeneousOppositeMap y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → Space_1 N, C.IntegralDifferentialBasis y (Fin.cons y V) → ∃ χ : Space_1 n → Space_1 N, AnalyticAt ℂ χ 0 ∧
      first_jet_vectors χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) ∧
    ∀ (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def local_section_derivative_bound : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.IntegralValuationPresentation K

def DifferentialExactnessHypotheses : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), field_point_condition φ →
  (∃ H : Space_1 N → Fin N → Fin N → ℂ, ContinuousOn H C.homogeneous_system_of_integral_extension ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.gram_form_eq_quadratic_of_sum δ φ y V = exists_hermitian_quadratic_potential (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.homogeneous_system_of_integral_extension, |φ y| ≤ b ∧ ∀ V, |C.gram_form_eq_quadratic_of_sum δ φ y V| ≤ b * measurable_fiber_integral_sum y V ∧ |mem_weight_subgroup_of_block_diagonal φ y V| ≤ b * measurable_fiber_integral_sum y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.gram_form_eq_quadratic_of_sum δ φ (c • y) (c • V + a • y) = C.gram_form_eq_quadratic_of_sum δ φ y V) ∧
  (∀ (X : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (B t)) → ContDiffAt ℝ 2 (fun t => box_approximation_bound δ φ (X t) (B t)) z ∧
      mem_weight_subgroup_of_block_diagonal (fun t => box_approximation_bound δ φ (X t) (B t)) z 1 = C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (B z)) →
      C.complex_curve_bound δ φ X = Real.circleAverage (fun z => box_approximation_bound δ φ (X z) (B z)) 0 1 - box_approximation_bound δ φ (X 0) (B 0)

def analytic_differential_condition_4 : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → Space_1 N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball a s) → ∫ z in ball a s, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) ≤ L →
    s ^ 2 * (exists_bounded_radical_certificate (deriv X a) / exists_bounded_radical_certificate (X a)) ≤ b * ∫ z in ball a s, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)

def curve_bound_dilation_estimate : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), field_point_condition φ → ∃ b, ∀ x X,
  C.BoundedAdjointLattice x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.BoundedAdjointLattice x (fun z => X (r * z)) ∧
    lattice_weight_sum (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) ∧
    |C.complex_curve_bound δ φ X - C.complex_curve_bound δ φ fun z => X (r * z)| ≤ b * lattice_weight_sum X * (-Real.log r)

def analytic_derivative_condition_93 : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), IsMeromorphicUnitAtCusp f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, IsMeromorphicUnitAtCusp g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def analytic_extension_condition : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), IsMeromorphicUnitAtCusp P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, IsMeromorphicUnitAtCusp U ∧ IsMeromorphicUnitAtCusp W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def local_section_analytic_differential_condition : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → Space_1 N), IsMeromorphicUnitAtCusp X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.analytic_frame_condition T (fun z => X (r * z)) B L

def bounded_analytic_curve_approximation : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (D : ℝ), field_point_condition φ →
  x ∈ C.homogeneous_system_of_integral_extension → C.analytic_growth_at_point x D → C.integer_parameter_condition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.analytic_curve_approximation δ φ ε x X ∧
    ε * (1 + lattice_weight_sum X) ≤ η ∧ C.complex_curve_bound δ φ X ≤ D

def Regular_1 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (ε : ℝ) (X : ℂ → Space_1 N),
  field_point_condition φ → 0 < ε → C.analytic_curve_approximation δ φ ε x X →
    ∃ Y, IsMeromorphicUnitAtCusp Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension

def analytic_derivative_condition_14 : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def analytic_differential_condition_16 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def local_section_analytic_derivative_condition_1 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.analytic_frame_condition T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.analytic_frame_condition T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (exp (η z) • X z) = 1) ∧ lattice_weight_sum (fun z => exp (η z) • X z) ≤ lattice_weight_sum X

def The_100 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), C.field_point_and_mordell_bounds δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.polynomial_cocycle_condition δ φ e σ c

def analytic_derivative_condition_65 : Prop := ∀ (N R : ℕ) (c : Space_1 N → Fin R → Fin R → ℂ) (S : Set (Space_1 N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → Space_1 N) (η : ℂ → Space_1 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * measurable_fiber_integral_sum (X z) (deriv X z) ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c (X t))) (η t))) z 1

def unit_ball_integral_sum_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), C.field_point_and_mordell_bounds δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.analytic_frame_condition T X B L → (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) → ∃ b : ℂ → Fin n → Space_1 N, analytic_growth_bound T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (b z j) ≤ n ∧ ∑ j, measurable_fiber_integral_sum (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ sum_100 (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (t • b t j)) z 1 ≤ A * (1 + lattice_weight_sum X)

def AnalyticLocalSection : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N, ∀ y B L, C.IntegralDifferentialBasis y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : Space_1 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.homogeneous_system_of_integral_extension ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def local_section_analytic_derivative_condition : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.analytic_frame_condition T X B L →
  analytic_growth_bound T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.HomogeneousOppositeMap (X z) (V z)) → ∃ Y, C.SmoothHomogeneousFamily ρ T' X V Y

def circle_average_variation_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (ρ T : ℝ), field_point_condition φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.analytic_frame_condition T X B L → analytic_growth_bound T V → C.SmoothHomogeneousFamily ρ T X V Y →
    CircleIntegrable (fun t => C.complex_curve_bound δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.complex_curve_bound δ φ (Y t)) 0 s ≤
      C.complex_curve_bound δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 + η)

def variation_norm {N : ℕ} (X V : ℂ → Space_1 N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (exists_bounded_radical_certificate (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / exists_bounded_radical_certificate (X z)) • deriv X z) -
    measurable_fiber_integral_sum (X z) (V z) * exists_bounded_radical_certificate (deriv X z)) / exists_bounded_radical_certificate (X z)

def analytic_derivative_condition_38 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.analytic_frame_condition T X B L → analytic_growth_bound T V → C.SmoothHomogeneousFamily ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) 0 s ≤ lattice_weight_sum X + s ^ 2 * (variation_norm X V a + η)

def complex_differentiability_condition : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → Space_1 N) (A : ℝ), analytic_growth_bound T X → analytic_growth_bound T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1 ∧ measurable_fiber_integral_sum (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    variation_norm X V a ≤ (∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (V t)) z 1) + 2 * A * lattice_weight_sum X

def analytic_parametrization_condition : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), 0 ≤ δ → C.field_point_and_mordell_bounds δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.analytic_frame_condition T X B L → C.BoundedAdjointLattice x X →
    (∀ Y, C.BoundedAdjointLattice x Y → C.local_exponent_sum_sub_correction δ φ ε Y ≤ C.local_exponent_sum_sub_correction δ φ ε X + θ) →
      -C.complex_curve_bound δ φ X - A * ε * (1 + lattice_weight_sum X) - η ≤ φ x

def analytic_pointwise_lower_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (D : ℝ), 0 ≤ δ →
  C.field_point_and_mordell_bounds δ φ → x ∈ C.homogeneous_system_of_integral_extension → C.analytic_growth_at_point x D → C.integer_parameter_condition δ x → -D ≤ φ x

end w_arith.Hyperbolic_1
