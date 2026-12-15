module
public import P.WeightedNormMulLe_M37356
public import P.DerivativePermutationIff_M23106
public import P.ExistsBoundAfterMatrixMap_M08993

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

def relative_polynomial (g : ℕ) : Type := FractionRing (polynomial_index_space_1 g)

instance relative_polynomial.relative_polynomial_field : Field (relative_polynomial g) := inferInstanceAs (Field (FractionRing (polynomial_index_space_1 g)))

instance relative_polynomial.relative_polynomial_algebra : Algebra (polynomial_index_space_1 g) (relative_polynomial g) :=
  inferInstanceAs (Algebra (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)))

instance relative_polynomial.relative_polynomial_is_fraction_ring : IsFractionRing (polynomial_index_space_1 g) (relative_polynomial g) :=
  inferInstanceAs (IsFractionRing (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)))

instance relative_polynomial.relative_polynomial_complex_algebra : Algebra ℂ (relative_polynomial g) :=
  ((algebraMap (polynomial_index_space_1 g) (relative_polynomial g)).comp (algebraMap ℂ (polynomial_index_space_1 g))).toAlgebra

instance relative_polynomial.relative_polynomial_complex_scalar_tower : IsScalarTower ℂ (polynomial_index_space_1 g) (relative_polynomial g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance relative_polynomial.relative_polynomial_rational_algebra : Algebra ℚ (relative_polynomial g) :=
  ((algebraMap (polynomial_index_space_1 g) (relative_polynomial g)).comp (algebraMap ℚ (polynomial_index_space_1 g))).toAlgebra

instance relative_polynomial.relative_polynomial_rational_scalar_tower : IsScalarTower ℚ (polynomial_index_space_1 g) (relative_polynomial g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def relative_degree_bound_2 (d : ℕ) (x : relative_polynomial g) : Prop :=
  ∃ (e : ℕ) (P Q : polynomial_index_space_1 g), Q ≠ 0 ∧ period_degree_condition (d + e) P ∧ period_degree_condition e Q ∧
    x * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) Q = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) P

namespace Cone

variable (𝒞 : Cone)

abbrev generated_field_subalgebra : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev coordinate_ring_quotient_mk (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.generated_field_subalgebra := Ideal.Quotient.mk 𝒞.I G

abbrev polynomial_aux_type (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.coordinate_ring_quotient_mk u)

def specialized_polynomial_system {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev combined_theta_values {M : ℕ} (index_equiv_3 : 𝒞.θ ≃ Der_100 g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.period_coordinate_family index_equiv_3 (fun y => value y τ) τ

end Cone

structure FramedConeData (g M : ℕ) where
  cone : Cone
  index_equiv_3 : cone.θ ≃ Der_100 g M
  frame_equiv : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  constant_coeff_pos_of_quadratic : 0 < c
  k₁_eq : cone.k₁ = matrix_size_bound_3 g
  dense_rational_place_criterion : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    (∀ G ∈ cone.I, aeval (cone.combined_theta_values index_equiv_3 value τ) G = 0) ∧
    (∃ α, aeval (cone.combined_theta_values index_equiv_3 value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.combined_theta_values index_equiv_3 value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.combined_theta_values index_equiv_3 value τ) (cone.W f) = c * derivation_divergence M τ (frame_equiv f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* relative_polynomial g
  evaluation_identity_1 : RingHom.ker ρ = cone.I
  map_X_inl : ∀ a, ρ (X (Sum.inl a)) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (theta_constant M (index_equiv_3 a))
  map_cone_weight : ∀ f, ρ (cone.W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M (frame_equiv f))
  D : (Fin g → Der_100 g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homogeneous_1 : ∀ E, (D E).IsWeightedHomogeneous cone.weighted_norm_mul_le (g + 2)
  map_matrix_element : ∀ E, ρ (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  root_weighted_homogeneous : root.IsWeightedHomogeneous cone.weighted_norm_mul_le 0
  map_root_1 : ρ root = algebraMap ℂ (relative_polynomial g) (residue_character_component M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homogeneous : ∀ k, (ch k).IsWeightedHomogeneous cone.weighted_norm_mul_le (4 ^ g)
  exists_integer_weights : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ,
    (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      ρ (ch k) = ∑ σ, (n σ : relative_polynomial g) *
        algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1
  polynomial_ne_zero_1 : ∀ k, ch k ∉ cone.I
  exists_polynomial_of_mem : ∀ F ∈ rational_polynomial_subalgebra g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F
  exists_mul_pow_mem_of_mem_minimal_prime : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : polynomial_index_space_1 g),
    F ∈ rational_polynomial_subalgebra g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F
  polynomial_degree_condition_124 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.weighted_norm_mul_le d → relative_degree_bound_2 d (ρ G)
  N₀ : ℕ
  initial_index_pos : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.polynomial_aux_type (C (N : ℤ) * ch k))
  matrix_of_diagonal_off_range : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.generated_field_subalgebra (cone.polynomial_aux_type (C (N : ℤ) * ch k)) (cone.coordinate_ring_quotient_mk (cone.W f))) = ⊤
  span_range_deriv_eq_top_of_transcendence_basis : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.generated_field_subalgebra (cone.polynomial_aux_type (C (N : ℤ) * ch k)) (cone.coordinate_ring_quotient_mk (D E))) = ⊤
  univariate_coordinate_grading : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    valuation_level_condition.ScaledCoordinateDerivations ℤ (fun s => algebraMap cone.generated_field_subalgebra (cone.polynomial_aux_type (C (N : ℤ) * ch k))
      (cone.coordinate_ring_quotient_mk (X (Sum.inl (index_equiv_3.symm (frame_equiv f s))))))
      (algebraMap cone.generated_field_subalgebra (cone.polynomial_aux_type (C (N : ℤ) * ch k)) (cone.coordinate_ring_quotient_mk (cone.W f)))
  Φ : Polynomial ℤ
  monic_1 : Φ.Monic
  prime_condition_4 : Polynomial.aeval root Φ ∈ cone.I
  separable_mod_prime : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.specialized_polynomial_system root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.specialized_polynomial_system root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.specialized_polynomial_system root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.specialized_polynomial_system root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.specialized_polynomial_system root ω)
      [Ideal.Quotient.mk (cone.specialized_polynomial_system root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.specialized_polynomial_system root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  exists_product_dvd_delta : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  mem_radical_span_of_basic_open_cover : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def nonempty_framed_cone_data_for_large_levels : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (FramedConeData g M)

theorem FramedConeData.lattice_theta_of_framed_cone {M : ℕ} (T : FramedConeData g M) : T.cone.LatticeThetaFunction g M :=
  ⟨T.k₁_eq, T.index_equiv_3, T.frame_equiv, T.value, T.c, by exact_mod_cast T.constant_coeff_pos_of_quadratic.ne', T.dense_rational_place_criterion⟩

end w_arith.AbelianHeights_1
