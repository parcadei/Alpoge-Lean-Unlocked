module
public import P.PeriodFrameValue_M35908

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

def derivation_bidegree (g M : ℕ) : Der_100 g M ⊕ Der_100 g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def theta_parameter_family (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (period_coordinate_value M τ) fun c => the_102 M τ z c

def polynomial_relation_condition_28 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) =>
          aeval (theta_parameter_family M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def polynomial_dependence_of_dimension_bound : Prop :=
  polynomial_relation_condition_28 → exists_nonzero_relation_mod_rank_ideal

end w_arith.AbelianHeights_1
