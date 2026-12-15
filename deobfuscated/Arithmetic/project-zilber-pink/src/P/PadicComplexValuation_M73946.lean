import P.ReductionAndAtlasHypotheses_M42106
import P.FiniteVariableFamily_M16108

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.R
open Matrix Complex MvPolynomial finite_scale_index finite_scale_index.H finite_scale_index.IsHypersurfacePresentation NumberField
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 IsFractionFieldImage exists_residue_specialization)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition InvariantPrincipalOpenData GermExpressionBound)
open is_admissible_matrix.galois_equivariant_correspondence_growth (definable_coordinate_bounds ht DifferentialHeightData matrix_subspace_map_condition)
abbrev PadicComplexValuation := ValuationSubring ℂ → Prop
def BoundedProjectionData (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℤ) : Submodule ℤ (transform_compatible D.n ℤ) := Submodule.span ℤ {w | hypersurface_transform_relation D y v w}
def intermediate_field_polynomial_condition_15 : Prop := ∀ (D : IsHypersurfacePresentation) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition g (Option d) e)) (Γ : Subgroup (GermExpressionBound g)), 2 ≤ X → Pol_100 X h →
  MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1) → bounded_orbit_condition X S Γ →
  conjugate_point_bound R c₀ X S → ∃ r y n β eve_101 T, PairedOrbitFiltration R (complexify_polynomial_1 h) S Γ X r y n β eve_101 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.norm_kronecker_eq_mul 3), root_coordinate_condition D U (R.pt false s.2.1) → D.HomogeneousMetricData U N v →
      projective_point_field_condition D (R.pt false s.2.1) (X ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∃ w ∈ BoundedProjectionData D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, TwoPointTestFunction D (fun u => R.pt false (β i u).1) b ∧ TwoPointTestFunction D (fun u => R.pt true (β i u).1) (arithmeticAction_1 (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction_1 (κ i).1 (R.pt false s.2.1) → IsFractionFieldImage K c fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → IsFractionFieldImage K c fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ false)
def CanonicalHeights_1 : Prop := universal_derivation_condition fun D C ζ => ∀ m n, graded_analytic_condition C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : PairedCoordinateIndices C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), ModularDivisibilityData I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v →
  projective_point_field_condition D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (ScaleDominates : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < ScaleDominates ∧ ScaleDominates ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), l.Prime → ¬ l ∣ ScaleDominates → 2 ≤ Y → ∃ w ∈ BoundedProjectionData D (x false) v,
    ∃ (G : PlaneCurveParametrizationData Λ L) (eval_sum_eq_zero_map : divisor_section_space_1 T →+* ℂ) (O : ValuationSubring L), ModularDivisibilityData I ζ x S X Z T ξ eval_sum_eq_zero_map N ∧ G.AffineRelationSystem I ξ ∧ G.witt_lift_compatibility_1 I (val eval_sum_eq_zero_map) x ∧
      FilteredValuationUnit T (G.K T ξ) (T 0 * aeval T J) ∧ SiegelGeometry.scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, Bou_100 Λ G.U (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[matrix_submodule T] L), B.card * K ≤ c * Module.finrank (matrix_submodule T) (G.K T ξ) ∧ IsSaturated_1 O B ∧
        ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → int_102 Λ (pow_100 l w) v' ξ G.U (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) I.t → exists_residue_specialization (G.K T ξ) σ ∈ B
def padic_coordinate_condition {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m : ℕ} (I : PairedCoordinateIndices C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → complex_coordinate_condition D.n ℝ) {k : Equ_100} (y : Fin m → k) (𝒬 : PadicComplexValuation) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, PairedAnticommutationRelations C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → intertwining_condition I Λ (pow_100 l v) v' P x (fun i => y i) O' I.t
def polynomial_method_condition : Prop := universal_derivation_condition fun D C ζ => ∀ m₀ m c₁, graded_analytic_condition C → root_of_unity_condition C ζ m₀ → graded_family_valuation_condition C → ∃ c : ℕ, ∀ (I : PairedCoordinateIndices C m) x (k : Equ_100) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, EtaleSolution I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → padic_coordinate_condition I ζ m₀ c₁ P x y 𝒬 →
  projective_point_field_condition D (x false) (P ^ c) ∨ DifferentialHeightData k 𝒬 (ht y / P + P ^ c)
open Classical in
def tagged_matrix_uniform_bound : Prop := universal_derivation_condition fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : PairedCoordinateIndices C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : Equ_100) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : PadicComplexValuation),
    weighted_tuple_condition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → EtaleSolution I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    padic_coordinate_condition I ζ m₀ c P x y 𝒬
def coordinate_neighborhood (t : Bool) : Prop := universal_derivation_condition fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : Equ_100) [NumberField k] ξ (P : ℕ), equivariant_coordinate_condition_1 C y k ξ → C.GeneratedFunctionAlgebra k y' → 2 ≤ P →
  ∃ ℱ : Finset PadicComplexValuation, ℱ.card ≤ P ^ c ∧ DifferentialHeightData k (fun O => (CoprimeTripleSequence C y O ↔ ¬ t) ∧
      (t → matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y')) O ∧ y' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : PairedCoordinateIndices C m) (x : _) (k' : Equ_100) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ EtaleSolution I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ padic_coordinate_condition I ζ m₀ c P' x η 𝒬
def polynomial_differentiability_condition_2 : Prop := finite_place_condition_10 → intermediate_field_polynomial_condition_15
def number_field_valuation_condition_169 : Prop := intermediate_field_polynomial_condition_15 → CanonicalHeights_1
def number_field_valuation_condition_20 : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily → is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_valuation_condition_5 → number_field_valuation_condition_12 → CanonicalHeights_1 → polynomial_method_condition
def analytic_system_condition : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily → is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice → tagged_matrix_uniform_bound → coordinate_neighborhood false
def theta_valuation_of_lie_and_matrix_hypotheses : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily → polynomial_method_condition → coordinate_neighborhood true → coordinate_neighborhood false → ∀ S : DerivationEmbeddingInvariance, (∀ D, graded_family_valuation_condition (S.C D)) → even_theta_root_of_unity_witnesses S → is_admissible_theta_system S → even_theta_relation_condition_1 S
end ArithmeticMatrix.R
