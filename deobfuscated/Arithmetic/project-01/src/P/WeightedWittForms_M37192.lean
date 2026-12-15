module
public import P.HomogeneousReductionMaps_M34499
public import P.AffineChartOfDegreeGrowth_M98793

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition

namespace Cone

variable (𝒞 : Cone)

def polynomial_complexity_bound_11 (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def exists_weighted_homogeneous_reduction_data (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p))).Separable ∧
      ∀ ω : PrimeLocalAnalysis.padic_matrix_set_transform p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : SmoothHomogeneousPresentation (PrimeLocalAnalysis.padic_matrix_set_transform p)) (𝒜 : PolynomialReconstructionConditions 𝒮),
          Nonempty (𝒞.HomogeneousReductionMaps (𝒞.specialized_root_ideal root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.weighted_norm_mul_le p = (p * e + b : ℕ)

structure WeightedWittForms {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → Pol_101 k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) w
  polynomial_cost_le_iterate : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.DifferentialGenericPoint y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.DifferentialGenericPoint y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) (P f) = ev k _ y (P f)

end Cone

namespace ExplicitInequalities_1

def weierstrass_height_bound (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def polynomial_size_cutoff (p₁ b s : ℕ) : ℕ := weierstrass_height_bound p₁ b (s * s)

def uniform_degree_bound_condition (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.exists_weighted_homogeneous_reduction_data g e b p₁ →
    𝒞.polynomial_complexity_bound_11 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.polynomial_degree_growth_condition g e b' fun _ => p₀ p₁ b' c

def weighted_witt_polynomial_bound_condition (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.exists_weighted_homogeneous_reduction_data g e b p₁ →
    𝒞.jacobian_level_condition s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.polynomial_degree_growth_condition g e b' fun _ => p₀ p₁ b' s

def weighted_witt_polynomial_growth_condition (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.polynomial_degree_growth_condition g e b p₁ →
    𝒞.polynomial_complexity_bound_11 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.polynomial_degree_growth_condition g e b' fun d => p₀ (p₁ d) b' c

end ExplicitInequalities_1

end w_arith.AbelianHeights_1
