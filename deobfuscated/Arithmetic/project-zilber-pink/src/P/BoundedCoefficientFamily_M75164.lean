import P.ExistsBoundedAnnihilatorOfAeval_M37478
import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
open IsHypersurfacePresentation

namespace IsHypersurfacePresentation
variable (D : IsHypersurfacePresentation)
def CompatibleValuationFamily (P : matrix_transformation_group D.n) (c : ℝ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, SiegelGeometry.DifferentialHeightData c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.exists_exponential_summability y * P.1.map (Int.cast : ℤ → ℝ)) χ
def witt_lift_neighborhood (y : complex_coordinate_condition D.n ℝ) : Set (complex_coordinate_condition D.n ℝ) := mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y)
def bounded_witt_lifts (S : Set (complex_coordinate_condition D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.SmallRangeSequence U y ∧ D.subalgebra_compatibility U N ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)
def BoundedCoefficientFamily (y : complex_coordinate_condition D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.SmallRangeSequence U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subobject_of_weighted_submodule y) ∧ D.subalgebra_compatibility U N
abbrev is_subalgebra_orbit_image := dyadic_derivation_condition D.L D.y₀ (D.norm_kronecker_eq_mul 3)
variable {D} (C : D.LevelIndexedCoordinateFamily)
def LevelIndexedCoordinateFamily.GeneratedFunctionAlgebra (k : IntermediateField ℚ ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def LevelIndexedCoordinateFamily.arithmetic_point_condition (k : IntermediateField ℚ ℂ) (y : complex_coordinate_condition D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end IsHypersurfacePresentation
def indexed_box_principle (P : ∀ (D : IsHypersurfacePresentation) (_ : ℕ) (κ : Type) [Fintype κ], (complex_coordinate_condition D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def valuation_reduction_principle : Prop := ∀ D : IsHypersurfacePresentation, ∃ (c : ℝ) (PP : Finset (matrix_transformation_group D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ P ∈ PP, D.CompatibleValuationFamily P c (arithmeticAction_1 γ y)
def analytic_differentiability_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧ ∀ y, D.CompatibleValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ a.set
def unlikely_intersection_height_bound : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.CompatibleValuationFamily P c y → D.lie_subspace_compatible U y → D.subalgebra_compatibility U N →
  ∃ v : transform_compatible D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0
def absolute_value_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def bounded_relation_of_valuation_cover : Prop := indexed_box_principle fun D M _ _ θ => ∀ W, SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W ↔
  SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) W = W
def holds_for_admissible_forms : Prop := indexed_box_principle fun D _ _ _ θ => ∀ y c₀, D.PowerSeriesIntegralModel y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.lie_subspace_compatible U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.analytic_sequence_of_auxiliary_hypotheses U (y 0)) ∧ ∀ a b,
    complex_family_growth a (fun t => D.co D.y₀ (y t)) → complex_family_growth b (fun t => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (y t)) → D.dyadic_quadratic_valuation_bound U (y 0) + 1 ≤ a + b
def local_approximation_bound : Prop := indexed_box_principle fun D M _ _ θ => ∀ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W →
  ∃ (B : Set (complex_coordinate_condition D.n ℝ)) (h : complex_coordinate_condition D.n ℝ → ℂ) (U : RootCorootAxioms D.n), B ⊆ W ∧ h ∈ SiegelGeometry.F.exists_valuation_comparison_family θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B) ∧
    (∀ f f', D.DifferentiablePointGerm f → D.DifferentiablePointGerm f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.ultrafilter_bounded U y ∧ B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrix_transformation_group D.n),
      (∀ i, γ i ∈ D.norm_kronecker_eq_mul M ∧ ∀ y ∈ B, arithmeticAction_1 (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def differential_field_condition_15 : Prop := indexed_box_principle fun D _ _ _ θ => ∀ (a : D.CompactDomainData) V (ε : ℝ), SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (complex_coordinate_condition D.n ℝ)) (v : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
      D.PowerSeriesIntegralModel y ∧ SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)
def alg_of_size_of_invariant_siegel_quot : Prop := indexed_box_principle fun D M _ _ θ => ∀ U y, D.lie_subspace_compatible U y →
  SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧
    SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) = D.dyadic_quadratic_valuation_bound U y
def unlikely_intersection_height_bound_3 : Prop := ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) σ y y' u, (S.C D).GaloisLevelCompatibility σ y y' u → D.sd y' = D.sd y ∧
  FinitePrefixPermutation u (D.subobject_of_weighted_submodule y) (D.subobject_of_weighted_submodule y') ∧ ∀ U, D.ultrafilter_bounded U y → ∃ U', D.ultrafilter_bounded U' y' ∧ FinitePrefixPermutation u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.dyadic_quadratic_valuation_bound U' y' = D.dyadic_quadratic_valuation_bound U y ∧
    ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ x' ∈ D.analytic_sequence_of_auxiliary_hypotheses U' y', ∃ v, (S.C D).GaloisLevelCompatibility σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y' = D.analytic_sequence_of_auxiliary_hypotheses U' y' ∧ ConjugatePeriodLattice N (v N) (γ.1 * u N)
def galois_level_hom_compatibility : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) σ α y y' y'' u u'', D.Hom D' α → C.GaloisLevelCompatibility σ y y' u →
  C'.GaloisLevelCompatibility σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ ScaledFiltrationCompatibility u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : IsHypersurfacePresentation) {g : ℕ} (U : RootCorootAxioms D.n) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) (y : complex_coordinate_condition D.n ℝ) (τ : SiegelGeometry.WittCoordinateLift g) : Prop :=
  D.ultrafilter_bounded U y ∧ τ ∈ SiegelGeometry.exi_130 g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, SiegelGeometry.PlaceSpecialization (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : complex_coordinate_condition D.n ℝ →ₗ[ℝ] SiegelGeometry.upper_half_plane_relation g ℝ, (∀ x, r (cartier_operator_of_perfect_field x) = SiegelGeometry.toR (ρ x)) ∧
      ∀ x ∈ derivation_residue_set U, SiegelGeometry.complex_of_rooted_direction_system τ * r x - r x * SiegelGeometry.complex_of_rooted_direction_system τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def coefficient_family_field_extension_condition : Prop := ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (g : ℕ) U ρ σ y y' u (τ τ' : SiegelGeometry.WittCoordinateLift g) v, Real D U ρ y τ →
  (S.C D).GaloisLevelCompatibility σ y y' u → SiegelGeometry.GaloisLevelCompatibility σ τ τ' v → SiegelGeometry.congruent_at_prime 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ FinitePrefixPermutation u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : SiegelGeometry.upper_half_plane_relation g ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → SiegelGeometry.exists_derivation_over_algebraic_extension A = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → SiegelGeometry.exists_derivation_over_algebraic_extension B = (d : ℚ) • ρ' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) →
        SiegelGeometry.congruent_at_prime N (v N * A) (B * v N)
def polynomial_family_property_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y u, C.GaloisLevelCompatibility σ y y u → ∀ a, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def special_locus_height_condition : Prop := ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation), SiegelGeometry.F.Spec D.X ((S.C D).θ 3) D.is_subalgebra_orbit_image D.witt_lift_neighborhood D.bounded_witt_lifts ((S.C D).ζ 3)
def theta_locus_cardinality_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  SiegelGeometry.F.DistinctProjectiveOrbit D.X θ D.witt_lift_neighborhood D.bounded_witt_lifts
def subfield_descent : Prop := (∀ D : IsHypersurfacePresentation, ∃ (r : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  SiegelGeometry.F.witt_lift_matrix_differential_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image) → matrix_differential_hypothesis_1
def is_admissible_theta_system (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  ∃ N, D.BoundedCoefficientFamily y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def weighted_degree_sequence_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k N, (S.C D).GeneratedFunctionAlgebra k y → D.BoundedCoefficientFamily y N →
  (S.C D).arithmetic_point_condition k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RootCorootAxioms D.n) (X : ℕ), U ≠ ⊥ ∧
    D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subalgebra_compatibility U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def even_theta_relations_condition_4 (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k U X, (S.C D).GeneratedFunctionAlgebra k y → D.ultrafilter_bounded U y → U ≤ D.subobject_of_weighted_submodule y → U ≠ ⊥ →
  D.subalgebra_compatibility U X → ∃ y₁ k₁, (S.C D).GeneratedFunctionAlgebra k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.subobject_of_weighted_submodule y₁) < Module.finrank ℚ (D.subobject_of_weighted_submodule y) ∧ ∀ N₁, D.BoundedCoefficientFamily y₁ N₁ → ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (X + N₁ + 2) ^ c
def theta_relations_field_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, SiegelGeometry.F.height_subfield_condition D.X ((S.C D).θ 3) D.witt_lift_neighborhood D.bounded_witt_lifts ⊥
def theta_field_of_admissible_even_system : Prop := ∀ S, is_admissible_theta_system S → weighted_degree_sequence_condition S → even_theta_relations_condition_4 S → theta_relations_field_condition S
def number_field_extension_condition_17 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : DerivationEmbeddingInvariance → Prop) (t : SiegelGeometry.F.zilber_pink_height_condition) (sys : ∃ S, W S) (spec : special_locus_height_condition) (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (st : subfield_descent)
    (pairing_bound_of_geometric_decay : ∀ S, W S → is_admissible_theta_system S) (ht : ∀ S, W S → is_admissible_theta_system S → weighted_degree_sequence_condition S) (lt : ∀ S, even_theta_relations_condition_4 S) (complex_of_rooted_direction_system : theta_field_of_admissible_even_system) : matrix_differential_hypothesis_1 := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (complex_of_rooted_direction_system S (pairing_bound_of_geometric_decay S w) (ht S w (pairing_bound_of_geometric_decay S w)) (lt S) D) (mem_of_iterate_smul_relation D _ _ _ b)⟩

end finite_scale_index
