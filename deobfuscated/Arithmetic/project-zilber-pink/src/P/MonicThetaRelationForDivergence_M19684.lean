module
public import P.ExistsUniformSiegelBound_M63948

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open MvPolynomial w_arith.AbelianHeights_1

def monic_theta_relation_for_divergence : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (matrix_size_bound_3 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel_1 τ →
        (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0

def polynomial_lifting_condition_10 : Prop :=
  monic_theta_relation_for_divergence → arithmetic_matrix_condition_6

end w_arith.AbelianHeights_1.dedekind_fiber
