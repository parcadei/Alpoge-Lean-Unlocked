module
public import P.IntegralConjugateFamily_M65406
public import P.UniformBoxBounds_M87300
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.MvPolynomialComposition_1
open Filter MvPolynomial w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.Moc_101

variable {n R : ℕ}

def Tangent_1 (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure SupportedTangentVector (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : Tangent_1 F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure IntegralZeroSetBounds (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def integer_coordinate_condition_2 (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, SupportedTangentVector F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def projected_lattice_set_condition {d : ℕ} (eval_complexity_bound : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (eval_complexity_bound a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def exists_integral_zero_with_coordinate_control : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (eval_complexity_bound : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, eval_complexity_bound a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), IntegralZeroSetBounds F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → projected_lattice_set_condition eval_complexity_bound D δ J T →
        ∃ x ∈ T, integer_coordinate_condition_2 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def complex_tuple_growth_condition {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (eval_complexity_bound : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → projected_lattice_set_condition eval_complexity_bound e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ complex_tuple_growth_condition ρ e J fun p : Fin k × Fin d => (x p.1 (eval_complexity_bound p.2) : ℚ)

def lattice_sequence_condition {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  IntegralZeroSetBounds F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ integer_coordinate_condition_2 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    complex_tuple_growth_condition ρ e J fun p : Fin k × Fin d => (y p.1.succ (eval_complexity_bound p.2) : ℚ)

def polynomial_absolute_value_bound : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, eval_complexity_bound a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ lattice_sequence_condition F par zc i₀ eval_complexity_bound C γ ρ e J r y

structure SmoothApproximationData {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : SmoothHomogeneousPresentation
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  reduction_of_canonical_height_hypotheses : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, lattice_sequence_condition F par zc i₀ eval_complexity_bound C γ ρ e (𝒮.J i) (r i) (y i)

def binary_polynomial_cover_property : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, eval_complexity_bound a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (SmoothApproximationData F par zc i₀ eval_complexity_bound C γ k ρ)

def rational_pair_value_property : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : SmoothApproximationData F par zc i₀ eval_complexity_bound C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.has_negligible_height (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (eval_complexity_bound p.2)) P = 0 → P = 0

def padic_direction_condition {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def intermediate_field_condition : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (eval_complexity_bound : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, eval_complexity_bound a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), IntegralZeroSetBounds F par zc i₀ C J r (Set.range y) → padic_direction_condition (η * J) y D →
      (∀ a l, Tangent_1 F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (eval_complexity_bound p.2)) →
        ∃ l : Fin k, integer_coordinate_condition_2 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def padic_polynomial_condition_1 : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def padic_coefficient_condition_1 : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def padic_evaluation_condition : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def multivariate_lattice_hypothesis : Prop := padic_polynomial_condition_1 → padic_coefficient_condition_1 → padic_evaluation_condition → intermediate_field_condition
def lattice_estimate_condition : Prop := directional_derivative_nonneg_criterion.ded_100 → rational_pair_value_property
def integer_lattice_condition : Prop := directional_derivative_nonneg_criterion.ded_100 → chart_number_field_extension_condition → number_field_polynomial_log_condition → V.Torsion_1.derivation_vectors_linear_independent → rational_pair_value_property →
  intermediate_field_condition → binary_polynomial_cover_property
def polynomial_abs_bound_of_valuation_chain : Prop := subfield_degree_condition → binary_polynomial_cover_property → polynomial_absolute_value_bound
def polynomial_system_property_6 : Prop := Choice → polynomial_absolute_value_bound → exists_integral_zero_with_coordinate_control

theorem differential_regularity_of_integrality (values : directional_derivative_nonneg_criterion.ded_100) (base_scheme : subfield_degree_condition) (analytic_family_specialization_1 : chart_number_field_extension_condition)
    (pole : number_field_polynomial_log_condition) (rank : V.Torsion_1.derivation_vectors_linear_independent) (choice : Choice) (box : padic_polynomial_condition_1)
    (component : padic_coefficient_condition_1) (integral : padic_evaluation_condition) (h_arg_7942 : multivariate_lattice_hypothesis) (negligible_height_of_weight_bound : lattice_estimate_condition)
    (sequence : integer_lattice_condition) (relation : polynomial_abs_bound_of_valuation_chain) (frames : polynomial_system_property_6) : exists_integral_zero_with_coordinate_control :=
  frames choice (relation base_scheme (sequence values analytic_family_specialization_1 pole rank (negligible_height_of_weight_bound values) (h_arg_7942 box component integral)))

end w_arith.PolynomialMeasure_10.MvPolynomialComposition_1
