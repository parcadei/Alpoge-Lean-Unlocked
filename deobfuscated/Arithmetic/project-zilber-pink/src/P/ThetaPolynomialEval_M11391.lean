module
public import P.DerivationBidegree_M22103
public import P.PeriodRelationIdeal_M99757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

def fourier_coefficient_at_scale {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def theta_polynomial_eval (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (theta_parameter_family M τ z) G

def derivation_polynomial_values (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => fourier_coefficient_at_scale M (theta_polynomial_eval M τ G) fun i => ((a i : ℕ) : ℤ)

def polynomial_measure_condition_5 : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l) → Siegel_1 τ →
    derivation_polynomial_values M l τ G = 0 → theta_polynomial_eval M τ G = 0

def independent_theta_polynomial_card_bound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} => derivation_polynomial_values M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def polynomial_measure_condition_27 : Prop :=
  period_relation_integral_continuity_condition → polynomial_measure_condition_5 → independent_theta_polynomial_card_bound → polynomial_relation_condition_28

end w_arith.AbelianHeights_1
