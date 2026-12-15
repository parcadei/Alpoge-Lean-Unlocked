module
public import P.DisjointAverageNormDistBounds_M58801
public import P.ExistsPosOfLocalEvalBounds_M24238

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
open Ari_102.Pri_101.PolynomialElimination_2

def polynomial_growth_condition_43 : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], recursive_quadratic_bound S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ recursive_quadratic_bound S N₁ ∧ disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
