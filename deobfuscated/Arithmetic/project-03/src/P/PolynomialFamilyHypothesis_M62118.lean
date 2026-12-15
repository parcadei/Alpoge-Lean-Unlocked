module
public import P.CoeffZeroAeval_M08028

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition

def polynomial_family_condition_11 : Prop :=
  ∀ (σ k : Type) [CommRing k] (w w' : σ → ℕ) (q : σ → Polynomial ℤ) (s : Finset σ),
    (∀ v, w v = 0 → v ∈ s ∧ (q v).Monic ∧ w' v = 0) →
    ∀ (d : ℕ) (G : MvPolynomial σ k), G.IsWeightedHomogeneous w d →
      ∃ G' : MvPolynomial σ k, G'.IsWeightedHomogeneous w d ∧
        G'.totalDegree ≤ d + ∑ v ∈ s, (q v).natDegree ∧
        G'.weightedTotalDegree w' ≤ G.weightedTotalDegree w' ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (z : σ → A),
          (∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) → aeval z G' = aeval z G

def polynomial_growth_condition_21 : Prop :=
  ∀ (𝒞 : Cone) (y : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ)), 𝒞.wt y = 0 →
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I →
    ∀ (A : Type) [CommRing A] (z : 𝒞.θ ⊕ 𝒞.η → A), (∀ G ∈ 𝒞.I, aeval z G = 0) →
      Polynomial.aeval (z (.inr y)) (q.map constantCoeff) = 0

def polynomial_computation_condition : Prop :=
  ∀ (𝒞 : Cone) (k : Type) [Field k] (z : 𝒞.θ ⊕ 𝒞.η → k), (∀ G ∈ 𝒞.I, aeval z G = 0) →
    (∀ m, z (.inl m) = 0) → ∀ y, 0 < 𝒞.wt y → z (.inr y) = 0

def polynomial_family_hypothesis_1 : Prop :=
  ∀ (𝒞 : Cone) (c : ℕ), 𝒞.polynomial_complexity_bound_11 c →
    ∀ (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] (x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
      (P : 𝒞.Φ → Pol_101 k 𝒞.depth), (∀ j, 𝒞.DifferentialGenericPoint (x j)) → 𝒞.WeightedWittForms x g w P →
      ∃ P' : 𝒞.Φ → Pol_101 k 𝒞.depth, 𝒞.WeightedWittForms x g w P' ∧ ∀ f, (P' f).totalDegree ≤ w + c

def polynomial_system_condition_29 : Prop := polynomial_family_condition_11 → polynomial_growth_condition_21 → polynomial_family_hypothesis_1

def exists_nonzero_witt_constant_of_weight : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (x : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
    (P : Pol_101 k 𝒞.depth), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    P.IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) w →
    weightedTotalDegree (fun v => v.1.2) P ≤ g → ev k _ x P ≠ 0 → ¬ p ∣ w ∨ p * g < w →
      ∃ m, (x (.inl m)).coeff 0 ≠ 0

def polynomial_relation_condition_66 : Prop := polynomial_computation_condition → exists_nonzero_witt_constant_of_weight

def polynomial_family_reduction : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] [Infinite k] [Finite D]
    (x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k) (g w m : ℕ) (P : 𝒞.Φ → Pol_101 k 𝒞.depth),
    (∀ j, ∃ a, (x j (.inl a)).coeff 0 ≠ 0) → 𝒞.WeightedWittForms x g w P →
      ∃ P' : 𝒞.Φ → Pol_101 k 𝒞.depth, 𝒞.WeightedWittForms x g (w + m) P'

def polynomial_elimination_condition_53 : Prop := valuation_extension_condition_26 → polynomial_family_reduction

def weighted_degree_condition_7 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (g w c : ℕ),
    root.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le 0 → q.Monic → Polynomial.aeval root q ∈ 𝒞.I →
    (q.map (Int.castRingHom k)).Separable →
    (∀ ω : k, Polynomial.aeval ω q = 0 → 𝒞.polynomial_ideal_bound_1 p (𝒞.specialized_root_ideal root ω) g w c) →
    ∀ (D : Type) [Finite D] (x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
      ∃ P : 𝒞.Φ → Pol_101 k 𝒞.depth, 𝒞.WeightedWittForms x g w P

end w_arith.AbelianHeights_1.ExplicitInequalities_1
