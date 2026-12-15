import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ExistsBoundedAnnihilatorOfAeval_M17741
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def residue_specialization_mem_principle : Prop := ∀ g M m n, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  projective_point_field_condition τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (ScaleDominates : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < ScaleDominates ∧ ScaleDominates ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → X ^ c < l →
    ∃ (G : GeneralPosition_1 g L) (eval_sum_eq_zero_map : divisor_section_space_1 T →+* ℂ) (O : ValuationSubring L), ModularDivisibilityData I c₀ t τ τ' S X Z T ξ eval_sum_eq_zero_map N ∧
      G.AffineRelationSystem I c₀ l ξ ∧ G.witt_lift_compatibility_1 c₀ l (val eval_sum_eq_zero_map) τ τ' ∧ FilteredValuationUnit T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → uni_109 (ξ I.ζ) G.U G.U' (exi_101 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[matrix_submodule T] L), B.card * K ≤ c * Module.finrank (matrix_submodule T) (G.K T ξ) ∧ IsSaturated_1 O B ∧
        ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 →
          int_102 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (exi_101 O σ) t → exists_residue_specialization (G.K T ξ) σ ∈ B
def number_field_valuation_condition_22 : Prop := ∀ g M m, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 30 R₀ ∧
  ∀ (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M) (τ τ' : WittCoordinateLift g)
  (k : Equ_100) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (v' : ℕ → HomogeneousDerivationPolynomial g ℤ) (𝒬 : Finset ℕ),
  EtaleSolution I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → intertwining_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O t) →
  projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def square_corner_number_field_condition : Prop := ∀ g M, Ari_100 g M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → PolynomialMatrix_4.uniform_level_bound_1 g M R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 34 R₀ ∧
  ∀ (τ : WittCoordinateLift g) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
  root_coordinate_condition 𝔥 τ → subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ preserves_tagged_data O σ ∧ ∃ c, σ (y c) ≠ y c) →
  projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end SiegelGeometry.weighted_degree_sequence_condition
