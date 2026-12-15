import P.ProjectiveKobayashiChain_M18323

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

def coordinate_representation_binop {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (c : Space_1 R) : Space_1 P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  transform_ideal_list_2 : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  the_104 : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.homogeneous_system_of_integral_extension,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (transform_ideal_list_2 l)) = MvPolynomial.eval y (∑ l', A l' * transform_ideal_list_2 l')
  fibre : ∀ y ∈ toCone.homogeneous_system_of_integral_extension, (∀ c, toCone.HomogeneousOppositeMap y (coordinate_representation_binop field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, coordinate_representation_binop value y c = 0 → coordinate_representation_binop field y c = 0) ∧
    (∃ c, coordinate_representation_binop field y c = y ∧ coordinate_representation_binop value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.HomogeneousOppositeMap y V → ∃ c, coordinate_representation_binop field y c = V) ↔ ∃ l, MvPolynomial.eval y (transform_ideal_list_2 l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def paired_bounds_of_parity_reduction : Set (Space_1 N) := {y ∈ C.homogeneous_system_of_integral_extension | ∃ l, MvPolynomial.eval y (C.transform_ideal_list_2 l) ≠ 0}

def specialization_at_marked_point (y : Space_1 N) (c : Fin n → Space_1 C.R) : Fin (n + 1) → Space_1 C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => coordinate_representation_binop C.value y (c j)

def Dua_100 (y : Space_1 N) (c : Fin n → Space_1 C.R) : Prop := y ∈ C.homogeneous_system_of_integral_extension ∧ LinearIndependent ℂ (C.specialization_at_marked_point y c)

def box_approximation_bound (δ : ℝ) (φ : Space_1 N → ℝ) (y : Space_1 N) (c : Fin n → Space_1 C.R) : ℝ :=
  (1 + δ) * Real.log (sum_100 (C.specialization_at_marked_point y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (exists_bounded_radical_certificate y) + φ y

def IntegralValuationPresentation (K : Space_1 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.homogeneous_system_of_integral_extension ∧
  (∀ y ∈ C.homogeneous_system_of_integral_extension, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.Dua_100 (X t) (c t)) →
      mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (C.specialization_at_marked_point (X t) (c t)))) z 1 = exists_hermitian_quadratic_potential (Matrix.of (K (X z))) (deriv X z)

def local_series_growth (X : ℂ → Space_1 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.paired_bounds_of_parity_reduction

def analytic_growth_at_point (x : Space_1 N) (D : ℝ) : Prop := ∀ X, C.local_series_growth X → X 0 = x → measurable_fiber_integral_sum x (deriv X 0) ≤ D

def integer_parameter_condition (δ : ℝ) (x : Space_1 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (c z)) →
    C.box_approximation_bound δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.box_approximation_bound δ 0 (X z) (c z)) 0 1

def complex_coordinate_family_condition_1 (T : ℝ) (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R) (L : ℂ → Fin (n + 1) → Space_1 C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension ∧ ∀ a b, L z a ⬝ᵥ C.specialization_at_marked_point (X z) (c z) b = if a = b then 1 else 0) ∧
    analytic_growth_bound T X ∧ analytic_growth_bound T c ∧ analytic_growth_bound T L

def has_analytic_bound (x : Space_1 N) (A : ℝ) : Prop := ∀ c : Fin n → Space_1 C.R, sum_100 (C.specialization_at_marked_point x c) ≤
  Real.exp A * exists_bounded_radical_certificate x ^ ((n + 1) * C.k) * sum_100 (Fin.cons x fun j => coordinate_representation_binop C.field x (c j) : Fin (n + 1) → Space_1 N)

end Pair

structure ConeMatrixWitness (N n : ℕ) extends Pair N n where
  pow_dvd_of_mem_sup_span : Space_1 N → Fin N → Fin N → ℂ
  left_integral_valuation_presentation : toPair.IntegralValuationPresentation pow_dvd_of_mem_sup_span

namespace ConeMatrixWitness
variable (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ)

def gram_form_eq_quadratic_of_sum (y V : Space_1 N) : ℝ :=
  (1 + δ) * exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V - ((n + 1) * (C.k + 1) - δ) * measurable_fiber_integral_sum y V + mem_weight_subgroup_of_block_diagonal φ y V

def effective_mordell_bound (y : Space_1 N) : Prop := ∃ c, C.Dua_100 y c ∧ ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) < n ∧
  Real.exp (-φ y) * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) < sum_100 (C.specialization_at_marked_point y c)

def field_point_and_mordell_bounds : Prop := field_point_condition φ ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, C.effective_mordell_bound δ φ y

def specialize_arithmetic_bound (y : Space_1 N) : ℝ := sInf {a | ∃ ψ, C.field_point_and_mordell_bounds δ ψ ∧ ψ y = a}

def complex_curve_bound (X : ℂ → Space_1 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)

def local_exponent_sum_sub_correction (ε : ℝ) (X : ℂ → Space_1 N) : ℝ := measurable_fiber_integral_sum (X 0) (deriv X 0) - C.complex_curve_bound δ φ X - ε * lattice_weight_sum X

def BoundedAdjointLattice (x : Space_1 N) (X : ℂ → Space_1 N) : Prop := C.toPair.local_series_growth X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1)

def analytic_curve_approximation (ε : ℝ) (x : Space_1 N) (X : ℂ → Space_1 N) : Prop :=
  C.BoundedAdjointLattice x X ∧ ∀ Y, C.BoundedAdjointLattice x Y → C.local_exponent_sum_sub_correction δ φ ε Y ≤ C.local_exponent_sum_sub_correction δ φ ε X

def polynomial_cocycle_condition (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.homogeneous_system_of_integral_extension, exists_bounded_radical_certificate y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.Dua_100 y c →
    (∀ ξ : Space_1 C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ coordinate_representation_binop C.value y (c j)) =
      exists_hermitian_quadratic_potential (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ sum_100 (C.specialization_at_marked_point y c)

end ConeMatrixWitness

def analytic_derivative_condition_3 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.homogeneous_system_of_integral_extension, (∃ c, C.Dua_100 y c) ∧
  (∀ c, C.Dua_100 y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), coordinate_representation_binop C.value y b = a₀ • C.specialization_at_marked_point y c 0 +
      ∑ j, a j • coordinate_representation_binop C.value y (c j) ∧ coordinate_representation_binop C.field y b = a₀ • y + ∑ j, a j • coordinate_representation_binop C.field y (c j)) ∧
    (y ∈ C.paired_bounds_of_parity_reduction ↔ C.IntegralDifferentialBasis y (Fin.cons y fun j => coordinate_representation_binop C.field y (c j)))) ∧
  (y ∈ C.paired_bounds_of_parity_reduction → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.paired_bounds_of_parity_reduction) ∧ ∃ A, ∀ᶠ x in 𝓝[C.homogeneous_system_of_integral_extension] y, C.has_analytic_bound x A) ∧
  ∀ (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.paired_bounds_of_parity_reduction →
    (∀ᶠ t in 𝓝 t₀, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) → ∃ c : Space_1 n → Fin n → Space_1 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.Dua_100 (χ t) (c t) ∧ ∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j)

def local_section_derivative_bound : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.IntegralValuationPresentation K

def DifferentialExactnessHypotheses : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), field_point_condition φ →
  (∃ H : Space_1 N → Fin N → Fin N → ℂ, ContinuousOn H C.homogeneous_system_of_integral_extension ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.gram_form_eq_quadratic_of_sum δ φ y V = exists_hermitian_quadratic_potential (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.homogeneous_system_of_integral_extension, |φ y| ≤ b ∧ ∀ V, |C.gram_form_eq_quadratic_of_sum δ φ y V| ≤ b * measurable_fiber_integral_sum y V ∧ |mem_weight_subgroup_of_block_diagonal φ y V| ≤ b * measurable_fiber_integral_sum y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.gram_form_eq_quadratic_of_sum δ φ (c • y) (c • V + a • y) = C.gram_form_eq_quadratic_of_sum δ φ y V) ∧
  (∀ (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.Dua_100 (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.box_approximation_bound δ φ (X t) (c t)) z ∧
      mem_weight_subgroup_of_block_diagonal (fun t => C.box_approximation_bound δ φ (X t) (c t)) z 1 = C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (c z)) → C.complex_curve_bound δ φ X =
      Real.circleAverage (fun z => C.box_approximation_bound δ φ (X z) (c z)) 0 1 - C.box_approximation_bound δ φ (X 0) (c 0)

def curve_bound_dilation_estimate : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), field_point_condition φ → ∃ b, ∀ x X,
  C.BoundedAdjointLattice x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.BoundedAdjointLattice x (fun z => X (r * z)) ∧
    lattice_weight_sum (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) ∧
    |C.complex_curve_bound δ φ X - C.complex_curve_bound δ φ fun z => X (r * z)| ≤ b * lattice_weight_sum X * (-Real.log r)

def analytic_differentiability_condition_11 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → Space_1 N), IsMeromorphicUnitAtCusp X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.complex_coordinate_family_condition_1 T (fun z => X (r * z)) c L

def analytic_regularity_condition_8 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → Space_1 N) (Y : ℂ → Space_1 N), (∀ i, C.local_series_growth (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.paired_bounds_of_parity_reduction → C.local_series_growth Y

def bounded_analytic_curve_approximation : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (D : ℝ), field_point_condition φ →
  x ∈ C.paired_bounds_of_parity_reduction → C.toPair.analytic_growth_at_point x D → C.toPair.integer_parameter_condition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.analytic_curve_approximation δ φ ε x X ∧
    ε * (1 + lattice_weight_sum X) ≤ η ∧ C.complex_curve_bound δ φ X ≤ D

def Regular_1 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (ε : ℝ) (X : ℂ → Space_1 N),
  field_point_condition φ → 0 < ε → C.analytic_curve_approximation δ φ ε x X →
    ∃ Y, IsMeromorphicUnitAtCusp Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension

def analytic_family_exp_rescaling : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.complex_coordinate_family_condition_1 T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.analytic_frame_condition T X B M → C.analytic_frame_condition T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.complex_coordinate_family_condition_1 T' (fun z => exp (η z) • X z) c L'

def The_100 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), C.field_point_and_mordell_bounds δ φ →
  ∃ h, C.polynomial_cocycle_condition δ φ h

def cone_family_integral_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), C.field_point_and_mordell_bounds δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.complex_coordinate_family_condition_1 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) → ∃ b : ℂ → Fin n → Space_1 C.R, analytic_growth_bound T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (coordinate_representation_binop C.field (X z) (b z j)) ≤ n ∧
      ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ sum_100 (C.specialization_at_marked_point (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (t • coordinate_representation_binop C.field (X t) (b t j))) z 1 ≤ A * (1 + lattice_weight_sum X)

def RegularDerivation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : Space_1 N × Space_1 C.R → Space_1 N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = coordinate_representation_binop C.field y c) ∧ ∀ c ∈ closedBall (0 : Space_1 C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.homogeneous_system_of_integral_extension → E (y, c) ∈ insert 0 C.homogeneous_system_of_integral_extension) ∧ (y ∈ C.paired_bounds_of_parity_reduction → E (y, c) ∈ insert 0 C.paired_bounds_of_parity_reduction)

def local_section_analytic_derivative_condition : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → Space_1 C.R),
  C.complex_coordinate_family_condition_1 T X c L → analytic_growth_bound T b → analytic_growth_bound T' (fun z => z • coordinate_representation_binop C.field (X z) (b z)) ∧
    ∃ Y, C.SmoothHomogeneousFamily ρ T' X (fun z => z • coordinate_representation_binop C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.paired_bounds_of_parity_reduction → Y t z ∈ C.paired_bounds_of_parity_reduction

def circle_average_variation_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (ρ T : ℝ), field_point_condition φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.complex_coordinate_family_condition_1 T X c L → analytic_growth_bound T V → C.SmoothHomogeneousFamily ρ T X V Y →
    CircleIntegrable (fun t => C.complex_curve_bound δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.complex_curve_bound δ φ (Y t)) 0 s ≤
      C.complex_curve_bound δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 + η)

def analytic_parametrization_condition : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ), 0 ≤ δ → C.field_point_and_mordell_bounds δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.complex_coordinate_family_condition_1 T X c L → C.analytic_frame_condition T X B M → C.BoundedAdjointLattice x X →
    C.has_analytic_bound x v → (∀ Y, C.BoundedAdjointLattice x Y → C.local_exponent_sum_sub_correction δ φ ε Y ≤ C.local_exponent_sum_sub_correction δ φ ε X + θ) →
      -C.complex_curve_bound δ φ X - A * ε * (1 + lattice_weight_sum X) - η - v ≤ φ x

def analytic_pointwise_lower_bound : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (x : Space_1 N) (D v : ℝ), 0 ≤ δ →
  C.field_point_and_mordell_bounds δ φ → x ∈ C.paired_bounds_of_parity_reduction → C.toPair.analytic_growth_at_point x D → C.toPair.integer_parameter_condition δ x → C.has_analytic_bound x v → -D - v ≤ φ x

end w_arith.Hyperbolic_1.Log_1
