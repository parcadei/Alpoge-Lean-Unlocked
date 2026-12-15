module
public import P.PeriodFrameCoordinates_M57805
public import P.ApproxByComplexPointsAvoidingZeroLocus_M14724
public import P.PolynomialRelationCondition_M49949

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

def exists_period_frame_fourier_expansion : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((upper_triangular_indices g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : upper_triangular_indices g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
        HasSum (fun T : upper_triangular_indices g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (period_frame_coordinates M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0) → Φ G = 0

def integral_continuity_condition : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def period_relation_integral_continuity_condition : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (frame_index_degree g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
        aeval (period_frame_coordinates M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def generic_period_frame_parametrization : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel_1 τ ∧ eval (period_frame_coordinates M τ) h ≠ 0) ∧
      ∀ x : Der_100 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel_1 τ → eval (period_frame_coordinates M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel_1 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * theta_value_at_level M τ c)
            (fun f => s ^ matrix_size_bound_3 g * derivation_divergence M τ f)

namespace ContinuousIntegrals

variable {g M : ℕ} {ε : Type}

def functional_relation_ideal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}) => F s τ.1)

def extended_frame_functions (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Der_100 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => theta_value_at_level M τ c) (Sum.elim (fun f τ => derivation_divergence M τ f) E)

def frame_index_weight (g M : ℕ) (h_mem_747 : ε → ℕ) : Der_100 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => matrix_size_bound_3 g) h_mem_747)

abbrev period_relation_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  functional_relation_ideal (extended_frame_functions M E)

abbrev matrix_function_family (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ period_relation_ideal M E

def matrix_function_bound_1 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_mem_747 : ε → ℕ) : Prop :=
  ∃ _ : (period_relation_ideal M E).IsPrime,
    (∀ P ∈ period_relation_ideal M E, ∀ m,
      weightedHomogeneousComponent (frame_index_weight g M h_mem_747) m P ∈ period_relation_ideal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ period_relation_ideal M E) ∧
    (∀ s, ContinuousOn (extended_frame_functions M E s) {τ | Siegel_1 τ}) ∧
    (∀ Q ∉ period_relation_ideal M E, ∀ τ, Siegel_1 τ →
      τ ∈ closure {τ' | Siegel_1 τ' ∧ aeval (fun s => extended_frame_functions M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ period_relation_ideal M E →
      IsIntegral (matrix_function_family M E)
        (algebraMap (matrix_function_family M E) (FractionRing (matrix_function_family M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (matrix_function_family M E) (FractionRing (matrix_function_family M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel_1 τ} ∧ ∀ τ, Siegel_1 τ →
        aeval (fun s => extended_frame_functions M E s τ) Q * v τ =
          aeval (fun s => extended_frame_functions M E s τ) P

def monic_theta_relation_for_divergence : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (matrix_size_bound_3 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel_1 τ →
        (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0

def matrix_bound_on_level_multiples : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    matrix_function_bound_1 g M (ε := Empty) Empty.elim Empty.elim

end ContinuousIntegrals

open ContinuousIntegrals

def continuous_integral_condition_14 : Prop := exists_period_frame_fourier_expansion → integral_continuity_condition

def continuous_integral_condition_6 : Prop :=
  exists_period_frame_fourier_expansion → period_frame_polynomial_conversion_condition → siegel_transform_action_laws → multivariate_polynomial_condition_70 →
    exponential_gaussian_polynomial_estimate → lattice_differential_continuity_condition → period_relation_integral_continuity_condition

def integral_continuity_bound : Prop := period_relation_integral_continuity_condition → polynomial_relation_elimination_condition

def continuous_integral_condition : Prop :=
  period_frame_polynomial_condition → generic_period_frame_parametrization → integral_polynomial_extension → polynomial_filtration_condition_1 → integral_continuity_condition →
    siegel_vanishing_of_eventually_zero → derivation_divergence_regularity → complex_lattice_continuous_derivative_condition → monic_theta_relation_for_divergence

def continuous_integral_condition_12 : Prop :=
  monic_theta_relation_for_divergence → polynomial_filtration_condition_1 → siegel_vanishing_of_eventually_zero → derivation_divergence_regularity →
    complex_lattice_continuous_derivative_condition → differential_continuity_hypothesis_1 → matrix_bound_on_level_multiples

end w_arith.AbelianHeights_1
