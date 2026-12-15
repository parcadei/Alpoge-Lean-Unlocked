import Mathlib
import P.ExistsRingMapsWithNilpotentImages_M34819
import P.NumberFieldCoordinateConditions_M11339
import P.CompatibleValuationFamily_M90262
import P.CoordinateEqConstantOutsideSupport_M76825
import P.ThetaDivisionTowerConstant_M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1

open Metric Polynomial EllipticFunctionArithmetic

noncomputable section

def ContainsSpecialLinear_1 (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (exists_ring_maps_with_nilpotent_images k M : ℝ)

def nested_polynomial_order_condition (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def NaturalScalarFamilyCondition (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, nested_polynomial_order_condition e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def real_exponent_factor (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def uniform_number_field_property_2 (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def polynomial_differential_condition_3 : Prop :=
  (∀ e e' g, e ≤ e' → NaturalScalarFamilyCondition e g → NaturalScalarFamilyCondition e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → NaturalScalarFamilyCondition e g → NaturalScalarFamilyCondition e g') ∧
  (∀ c : ℂ, NaturalScalarFamilyCondition 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → NaturalScalarFamilyCondition e g → NaturalScalarFamilyCondition e (fun t => c * g t)) ∧
  (∀ e g, NaturalScalarFamilyCondition e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → NaturalScalarFamilyCondition e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → nested_polynomial_order_condition e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      NaturalScalarFamilyCondition e (fun t => g (c + ρ * t))
def polynomial_differentiation_property_1 : Prop :=
  ∀ e f g, 2 ≤ e → NaturalScalarFamilyCondition e f → NaturalScalarFamilyCondition e g →
    NaturalScalarFamilyCondition (e ^ 7) (fun t => f t + g t) ∧ NaturalScalarFamilyCondition (e ^ 7) (fun t => f t - g t) ∧
      NaturalScalarFamilyCondition (e ^ 7) (fun t => f t * g t) ∧ NaturalScalarFamilyCondition (e ^ 7) (deriv f)
def differential_polynomial_condition_23 : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → nested_polynomial_order_condition e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ real_exponent_factor e / d * ‖g t‖
def derivative_degree_condition : Prop :=
  ∀ e g, NaturalScalarFamilyCondition e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → uniform_number_field_property_2 S d t → ‖deriv g t‖ ≤ real_exponent_factor e / d * ‖g t‖

def matrix_entry_transform {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def iterated_derivative_bound {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, iterated_derivative_bound C t k (matrix_entry_transform U i j)
def special_linear_polynomial_differential_condition : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → iterated_derivative_bound C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def matrix_index_family_2 : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    iterated_derivative_bound C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def derivative_coefficient_condition : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, NaturalScalarFamilyCondition e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → uniform_number_field_property_2 S d t →
          iterated_derivative_bound (real_exponent_factor (e ^ 49 ^ k) / d) t k U
def Com_101 {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def finite_set_vanishing_condition (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → uniform_number_field_property_2 S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def complex_matrix_function_condition_2 {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, NaturalScalarFamilyCondition M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → uniform_number_field_property_2 S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def mv_polynomial_derivative_bound : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), ContainsSpecialLinear_1 M → complex_matrix_function_condition_2 M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ exists_ring_maps_with_nilpotent_images 6 M ∧
      ∀ Y, Com_101 N Y → finite_set_vanishing_condition (exists_ring_maps_with_nilpotent_images 6 M) r S (Y a₀)
def parameter_pair_condition (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def analytic_ball_bound_1 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), ContainsSpecialLinear_1 M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → finite_set_vanishing_condition M r S f → parameter_pair_condition (T 3 M) 32 f 0 (1 / 2)
def bounded_relation_complexity_of_projection (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def complex_binary_matrix (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def partial_derivative_condition : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ matrix_point_compatibility) →
    (∀ t ∈ ball (0 : ℂ) 1, complex_differential_factor (β t) ≠ 0 ∧ complex_differential_factor (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        Com_101 (fun a b t => complex_binary_matrix (deriv (fun s => complex_differential_factor (β s)) t / complex_differential_factor (β t))
          (deriv (fun s => complex_differential_factor (β s)) t / (complex_differential_factor (β t) - 1728)) a b) Y ∧
        Com_101 (fun a b t => complex_binary_matrix (deriv (fun s => complex_differential_factor (β s)) t / complex_differential_factor (β t))
          (deriv (fun s => complex_differential_factor (β s)) t / (complex_differential_factor (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = bounded_relation_complexity_of_projection (β t) ∧ Y' 0 t = β t * Y 0 t
def iterated_derivative_condition : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), ContainsSpecialLinear_1 M →
    Fintype.card ι ≤ M → (∀ j, complex_matrix_function_condition_2 M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, complex_matrix_function_condition_2 (exists_ring_maps_with_nilpotent_images 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, Com_101 (N j) (Y j)) → Com_101 N' (fun a t => ∏ j, Y j (a j) t)
def polynomial_branch_condition (G : ℂ[X][X]) (IsTerm : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ matrix_point_compatibility) ∧ ∀ u ∈ Ω, evalEval (IsTerm u) (complex_differential_factor (β u)) G = 0
def jet_eval {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, bounded_relation_complexity_of_projection (β k u) ^ E
def polynomial_map_differential_condition : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), ContainsSpecialLinear_1 M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, nested_polynomial_order_condition M (G k)) →
    (∀ k, polynomial_branch_condition (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, complex_differential_factor (β k t) ≠ 0 ∧ complex_differential_factor (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      parameter_pair_condition (T 14 M) 32 (jet_eval M Q β) c (ρ / 2)
def elliptic_derivative_bound : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), ContainsSpecialLinear_1 M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → parameter_pair_condition M 4 f c ρ → EllipticFunctionArithmetic.A.complex_function_growth_condition M ((M : ℝ) ^ 3) ρ f c

def half_support_integral : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), ContainsSpecialLinear_1 M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_loc_1633 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_loc_1633 (EllipticFunctionArithmetic.A.exists_aeval_compatible_specialization μ κ * ρ), EllipticFunctionArithmetic.A.complex_function_growth_condition μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_loc_1633 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η (ball h_loc_1633 (EllipticFunctionArithmetic.A.exists_aeval_compatible_specialization μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def paired_coordinate_map_2 : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), ContainsSpecialLinear_1 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      AuxiliaryPolynomialBounds F r (η / 2) U N → AuxiliaryPolynomialBounds c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      AuxiliaryPolynomialBounds F r η U N → AuxiliaryPolynomialBounds c r η U N
def RationalBoxApproximation (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def Wro_100 (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def EquivariantAnalyticProjection (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (RationalBoxApproximation α β) ∧ ∀ u ∈ RationalBoxApproximation α β, φ (u + 1) = φ u
def trace_mul_nilpotent_eq_zero (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * eval_product_coeff_relation (-(k : ℂ) * (x + y * Complex.I))
def special_linear_polynomial_derivative_bound : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), EquivariantAnalyticProjection α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, trace_mul_nilpotent_eq_zero φ y' k = trace_mul_nilpotent_eq_zero φ y k) ∧
    (∀ u ∈ RationalBoxApproximation α β, HasSum (fun k : ℤ => trace_mul_nilpotent_eq_zero φ y k * eval_product_coeff_relation ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖trace_mul_nilpotent_eq_zero φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def complex_growth_condition (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, EquivariantAnalyticProjection α β (φ i)) ∧ ∀ u ∈ RationalBoxApproximation α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def wronskian_product_auxiliary_polynomial_bounds (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → parameter_pair_condition M 4 f u ρ
def integer_window (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def truncated_polynomial_value (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ integer_window M, (P k).eval u * eval_product_coeff_relation ((k : ℂ) * u)
def differential_system_condition_2 : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), ContainsSpecialLinear_1 M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → complex_growth_condition M α β f →
    wronskian_product_auxiliary_polynomial_bounds M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ Wro_100 α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - truncated_polynomial_value M P w‖ ≤ η * m
def differential_elimination_condition : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), ContainsSpecialLinear_1 M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ integer_window M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ integer_window M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖truncated_polynomial_value M (P α) u - (P α k).eval u * eval_product_coeff_relation ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖eval_product_coeff_relation ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖truncated_polynomial_value M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖eval_product_coeff_relation ((k : ℂ) * u)‖)
def polynomial_jacobian_condition_1 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), ContainsSpecialLinear_1 M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, parameter_pair_condition M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def polynomial_differential_condition_18 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), ContainsSpecialLinear_1 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, complex_growth_condition M α β (fun u => c a u i)) →
    (∀ a i, wronskian_product_auxiliary_polynomial_bounds M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ RationalBoxApproximation α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η (Wro_100 α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end ContinuousDifferentiability_1
