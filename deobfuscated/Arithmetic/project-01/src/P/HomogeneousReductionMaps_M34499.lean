module
public import P.CompatiblePolynomialPresentation_M33740

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition

structure Cone.HomogeneousReductionMaps (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : SmoothHomogeneousPresentation k} (𝒜 : PolynomialReconstructionConditions 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  projection_map : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  algebra_map_surjective : Function.Surjective toBase
  surjectivity_eq : Function.Surjective projection_map
  quotient_ker_eq : RingHom.ker toBase = 𝒞.I
  nonzero_condition : RingHom.ker projection_map = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
  polynomial_witness : ∀ G, 𝒮.red (toBase G) = projection_map (map (Int.castRingHom k) G)
  exists_auxiliary_of_orbit_approximation : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le d ∧ projection_map G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  exists_marked_curve_family : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (exists_marked_curve_family f i)))
  localized_derivation_coordinates : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  quotient_identity : ∀ φ, φ ∉ Set.range index → projection_map (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.field_coordinate_relations x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.Regular_1 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.CompatiblePolynomialPresentation.bottom_homogeneous_reduction_maps {𝒞 : Cone} {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮}
    (ρ : 𝒞.CompatiblePolynomialPresentation 𝒜) : 𝒞.HomogeneousReductionMaps ⊥ 𝒜 :=
  { ρ with nonzero_condition := by rw [sup_bot_eq, ρ.nonzero_condition] }

def Cone.specialized_root_ideal (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.cone_degree_condition (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p))).Separable ∧
      ∀ ω : PrimeLocalAnalysis.padic_matrix_set_transform p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : SmoothHomogeneousPresentation (PrimeLocalAnalysis.padic_matrix_set_transform p)) (𝒜 : PolynomialReconstructionConditions 𝒮),
          Nonempty (𝒞.HomogeneousReductionMaps (𝒞.specialized_root_ideal root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.weighted_norm_mul_le p = (p * e + b : ℕ)

def Cone.polynomial_ideal_bound_1 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → Pol_101 k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.DifferentialGenericPoint y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) (P f) = ev k _ y (P f)

namespace valuation_level_condition

def homogeneous_reduction_elimination_condition : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.cone_degree_condition g e b → 𝒞.affine_chart_data g e b

def homogeneous_reduction_evaluation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : SmoothHomogeneousPresentation k) (𝒜 : PolynomialReconstructionConditions 𝒮)
    (ρ : 𝒞.HomogeneousReductionMaps J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), FrobeniusDerivation p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.projection_map (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def polynomial_system_hypothesis_2 : Prop := witt_coeff_one_frobenius_derivation → homogeneous_reduction_evaluation_condition

def homogeneous_reduction_degree_condition : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : SmoothHomogeneousPresentation k) (𝒜 : PolynomialReconstructionConditions 𝒮)
    (ρ : 𝒞.HomogeneousReductionMaps J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : Pol_101 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.projection_map (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.exists_marked_curve_family f i))).coeff 1) P

def polynomial_support_condition_21 : Prop := polynomial_substitution_condition_1 → homogeneous_reduction_degree_condition

def polynomial_certificate_condition : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : SmoothHomogeneousPresentation k) (𝒜 : PolynomialReconstructionConditions 𝒮) (w : ℕ),
    Nonempty (𝒞.HomogeneousReductionMaps J 𝒜) → 0 < 𝒮.dim → 𝒮.weighted_norm_mul_le p = w →
      𝒞.polynomial_ideal_bound_1 p J 𝒮.dim w c

def polynomial_extension_hypothesis_2 : Prop :=
  witt_coeff_one_frobenius_derivation → homogeneous_reduction_evaluation_condition → homogeneous_reduction_degree_condition → exists_nonvanishing_weighted_frame_polynomials → polynomial_certificate_condition

def polynomial_growth_hypothesis_2 : Prop := polynomial_certificate_condition → homogeneous_reduction_elimination_condition

end valuation_level_condition

end w_arith.AbelianHeights_1
