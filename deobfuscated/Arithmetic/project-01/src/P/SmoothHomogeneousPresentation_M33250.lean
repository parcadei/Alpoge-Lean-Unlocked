import P.MemLocalRingOfMemChart_M79517

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure SmoothHomogeneousPresentation {s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : HasTrdeg_1 k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)
  indicator_transform_mono : ∀ b, Y₀.exists_chart_for_parameter_fiber (b₀ b) ≤ Y.exists_chart_for_parameter_fiber b
  exists_chart_denominator_outside_prime : ∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), projective_fiber_condition Y₀ Y g d (b₀ b) b q z a l

abbrev chart_submodule {s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K) :=
  chart_submodule_1 Y b (chart_polynomial_span Y₀ Y g d (b₀ b) b)

abbrev formsOn_1 {s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.exists_chart_for_parameter_fiber b) (Module.Dual K (polynomial_data_5 k K)) :=
  polynomial_dual_submodule Y b (chart_submodule Y₀ Y g d b₀ b)

structure PrimitiveElementDerivationData {s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → polynomial_data_5 k K
  ω : Fin P → Module.Dual K (polynomial_data_5 k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  one_le_exponent : 1 ≤ e
  arithmetic_bound_1 : 1 ≤ eB
  indexed_polynomial_eq : ∀ i l, (σ i l).IsHomogeneous e
  homogeneous_mul_x_pow_identity : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  homogeneous_degree_identity : ∀ a, (u a).IsHomogeneous (kf + 1)
  nonzero_family : ∀ l, (B l).IsHomogeneous eB
  coefficient_eq : ∀ i l, aeval Y.x (σ i l) = polynomial_value_at (ν i) (Y.x l)
  indexed_row_identity : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  valuation_one_sub_mul_eq_one : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  scalar_action_eq_mul : ∀ l, aeval Y.x (B l) = β l
  pointwise_bound : ∀ b, chart_submodule Y₀ Y g d b₀ b =
    Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  omega_comparison : ∀ b, formsOn_1 Y₀ Y g d b₀ b =
    Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  polynomial_row_bound : ∀ b, chart_polynomial_span Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  the_104 : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
