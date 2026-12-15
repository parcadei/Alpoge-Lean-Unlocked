module
public import P.DerivationRankConditions_M93282
public import P.WittCoordinateLift_M36453
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [h_loc_2231 : Fintype θ]
  [integral_polynomial_instance : Fintype η]
  [h_loc_15118 : Fintype Φ]
  [transformed_component : Fintype A]
  [h_loc_23986 : DecidableEq θ]
  [integral_instance : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  eventually_filtration_succ_eq : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  weighted_homogeneous_2 : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  section_mem_ring_of_prime_power_window : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  polynomial_family_spec : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  mul_right_compatibility : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.h_loc_2231 Cone.integral_polynomial_instance Cone.h_loc_15118 Cone.transformed_component Cone.h_loc_23986 Cone.integral_instance

namespace Cone

variable (𝒞 : Cone)

def weighted_norm_mul_le : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def DifferentialGenericPoint {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def affine_chart_data (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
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

def period_coordinate_family {g M : ℕ} (index_equiv_3 : 𝒞.θ ≃ Der_100 g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => theta_value_at_level M τ (index_equiv_3 a)) value

def LatticeThetaFunction (g M : ℕ) : Prop :=
  𝒞.k₁ = matrix_size_bound_3 g ∧
    ∃ (index_equiv_3 : 𝒞.θ ≃ Der_100 g M) (frame_equiv : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.period_coordinate_family index_equiv_3 (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.period_coordinate_family index_equiv_3 (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.period_coordinate_family index_equiv_3 (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.period_coordinate_family index_equiv_3 (fun y => value y τ) τ) (𝒞.W f) = c * derivation_divergence M τ (frame_equiv f)

end Cone

def exists_theta_cone_with_affine_chart : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.LatticeThetaFunction g M ∧ 𝒞.affine_chart_data g (g * matrix_size_bound_3 g - 2) b

end w_arith.AbelianHeights_1
