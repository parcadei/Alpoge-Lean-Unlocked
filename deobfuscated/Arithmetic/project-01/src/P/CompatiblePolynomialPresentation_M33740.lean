module
public import P.Value_M21121
public import P.WeightedNormMulLe_M37356

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition

structure Cone.CompatiblePolynomialPresentation (𝒞 : Cone) {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} (𝒜 : PolynomialReconstructionConditions 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  projection_map : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  algebra_map_surjective : Function.Surjective toBase
  surjectivity_eq : Function.Surjective projection_map
  quotient_ker_eq : RingHom.ker toBase = 𝒞.I
  nonzero_condition : RingHom.ker projection_map = 𝒞.I.map (map (Int.castRingHom k))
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

def Cone.cone_parameter_condition (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : SmoothHomogeneousPresentation (PrimeLocalAnalysis.padic_matrix_set_transform p)) (𝒜 : PolynomialReconstructionConditions 𝒮), Nonempty (𝒞.CompatiblePolynomialPresentation 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.weighted_norm_mul_le p = (p * e + b : ℕ)

namespace valuation_level_condition

def multivariate_relation_hypothesis : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.cone_parameter_condition g e b → 𝒞.affine_chart_data g e b

def polynomial_substitution_condition_1 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def presentation_polynomial_identity_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (ρ : 𝒞.CompatiblePolynomialPresentation 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), FrobeniusDerivation p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.projection_map (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def polynomial_transform_condition_6 : Prop := witt_coeff_one_frobenius_derivation → presentation_polynomial_identity_condition

def presentation_polynomial_factorization_condition : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (ρ : 𝒞.CompatiblePolynomialPresentation 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : Pol_101 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.projection_map (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.exists_marked_curve_family f i))).coeff 1) P

def polynomial_transform_bound : Prop := polynomial_substitution_condition_1 → presentation_polynomial_factorization_condition

def polynomial_transform_relation : Prop :=
  witt_coeff_one_frobenius_derivation → presentation_polynomial_identity_condition → presentation_polynomial_factorization_condition → exists_nonvanishing_weighted_frame_polynomials → multivariate_relation_hypothesis

end valuation_level_condition

end w_arith.AbelianHeights_1
