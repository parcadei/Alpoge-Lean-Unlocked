import P.AdjointOrbitApproximation_M38193
import P.ThetaRelationEmbedding_M46223
import P.NumberFieldApproximationData_M32103

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

def padic_valuation_condition_1 {p : ℕ} (v : PadicComplexValuation p) : Prop := ∃ u : multivariate_polynomial_analytic_hypothesis.Pad_200 p, IntegralValuations_3.val_166 u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def even_theta_prime_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), s.L = H.L ∧ growth_subalgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (padic_valuation_condition_1 v → ∃ 𝒜 Φ, CoprimePullbackConditions v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ local_section_root_condition 𝒜 r (3 * m) c 𝔱))

end finite_scale_index.integral_matrix_polynomial_bound
