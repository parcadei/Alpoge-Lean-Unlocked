module
public import P.ArithmeticConditionOfMatrixBound_M97727
public import P.WeightedNormMulLe_M37356

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace Cone

variable (𝒞 : Cone)

def jacobian_level_condition (s : ℕ) : Prop :=
  ∃ (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ)),
    Ideal.span (exists_finite_bihomogeneous_relations : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I ∧ exists_finite_bihomogeneous_relations.card ≤ s ∧
    (∀ G ∈ exists_finite_bihomogeneous_relations, G.totalDegree ≤ s ∧ ∀ a, |G.coeff a| ≤ s) ∧
    (∀ y, (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I ∧
      (q y).natDegree ≤ s ∧
      ∀ k, ((q y).coeff k).totalDegree ≤ s ∧ ∀ a, |((q y).coeff k).coeff a| ≤ s) ∧
    Fintype.card 𝒞.θ ≤ s ∧ Fintype.card 𝒞.η ≤ s ∧ Fintype.card 𝒞.Φ ≤ s ∧ Fintype.card 𝒞.A ≤ s ∧
    (∀ y, 𝒞.wt y ≤ s) ∧ 𝒞.k₁ ≤ s ∧
    (∀ f, (𝒞.W f).totalDegree ≤ s ∧ ∀ a, |(𝒞.W f).coeff a| ≤ s) ∧
    (∀ α, (𝒞.Δ α).totalDegree ≤ s ∧ ∀ a, |(𝒞.Δ α).coeff a| ≤ s) ∧
    (∀ α i, (𝒞.eqn α i).totalDegree ≤ s ∧ ∀ a, |(𝒞.eqn α i).coeff a| ≤ s)

def polynomial_degree_growth_condition (g e b : ℕ) (p₀ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
    ∀ x : Fin d → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) (PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
      ∃ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.DifferentialGenericPoint y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) (P f) =
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f)

theorem affine_chart_of_degree_growth {g e b : ℕ} {p₀ : ℕ → ℕ} (h : 𝒞.polynomial_degree_growth_condition g e b p₀) :
    𝒞.affine_chart_data g e b := fun d => ⟨p₀ d, fun p _ hp => h d p hp⟩

end Cone

def polynomial_bound_specification (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, 𝒞.LatticeThetaFunction g M ∧ 𝒞.jacobian_level_condition (s g M) ∧
      𝒞.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) (b g M) (p₀ g M)

def exists_computable_polynomial_bound_parameters : Prop :=
  ∃ (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ),
    Computable M₀ ∧ Computable₂ s ∧ Computable₂ b ∧
      Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2) ∧ polynomial_bound_specification M₀ s b p₀

theorem number_field_bound_of_polynomial_estimate {M₀ : ℕ → ℕ} {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ}
    (h : polynomial_bound_specification M₀ s b p₀) : exists_theta_cone_with_affine_chart := by
  intro g hg
  obtain ⟨hpos, h'⟩ := h g hg
  refine ⟨M₀ g, hpos, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, hθ, -, hS⟩ := h' M hM hdvd
  exact ⟨𝒞, b g M, hθ, 𝒞.affine_chart_of_degree_growth hS⟩


def polynomial_threshold_condition (M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → matrix_dimension_condition g M

theorem number_field_matrix_of_level_bound {M₀ : ℕ → ℕ} (h : polynomial_threshold_condition M₀) : arithmetic_matrix_condition_6 :=
  fun g hg => ⟨M₀ g, (h g hg).1, (h g hg).2⟩

end w_arith.AbelianHeights_1
