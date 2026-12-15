import P.BoundedCoefficientFamily_M75164
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
open IsHypersurfacePresentation

def inv_height_bound_iff_mul_mem {n : ℕ} (γ : matrix_transformation_group n) : transform_compatible n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def exists_uniform_bound_of_small_sq_integral {n : ℕ} (U : RootCorootAxioms n) : Submodule ℂ (complex_coordinate_condition n ℂ) := Submodule.span ℂ ((fun x => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) '' (U : Set (complex_coordinate_condition n ℚ)))
def exists_positive_trace_ratio {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace IsHypersurfacePresentation
variable (D : IsHypersurfacePresentation)
def exists_common_valuation_denominator (U : RootCorootAxioms D.n) : RootCorootAxioms D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def aev_100 (U : RootCorootAxioms D.n) : RootCorootAxioms D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Submodule ℂ (complex_coordinate_condition D.n ℂ) := exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.range (D.pm y).mulVecLin
def HomogeneousMetricData (U : RootCorootAxioms D.n) (N : ℕ) (v : transform_compatible D.n ℤ) : Prop := 0 < N ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0
def complex_matrix_function_condition (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ D.aev_100 (D.subobject_of_weighted_submodule y) = ⊥
def perturbed_intersection_bound (S K : Set (complex_coordinate_condition D.n ℝ)) : Set (Set (complex_coordinate_condition D.n ℝ)) :=
  {Y | (∃ γ, real_matrix_condition D.L D.y₀ γ ∧ Y = arithmeticAction_1 γ '' S) ∧ (Y ∩ K).Nonempty}
def GeneralPosition_1 (S : Set (complex_coordinate_condition D.n ℝ)) (x : complex_coordinate_condition D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ x ∈ S → arithmeticAction_1 γ '' S = S
def root_algebra_compatibility (B : Set (complex_coordinate_condition D.n ℝ)) : Prop :=
  ∀ f f', D.DifferentiablePointGerm f → D.DifferentiablePointGerm f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def MonotoneSubadditiveFunctional (B : Set (complex_coordinate_condition D.n ℝ)) (U : RootCorootAxioms D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrix_transformation_group D.n),
  (∀ i, γ i ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ y ∈ B, arithmeticAction_1 (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (inv_height_bound_iff_mul_mem (γ i) - 1)
variable {D} (C : D.LevelIndexedCoordinateFamily)
def LevelIndexedCoordinateFamily.conjugate_orbit_condition (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (N : ℕ) (x x' : complex_coordinate_condition D.n ℝ) : Prop := ∃ v, C.GaloisLevelCompatibility σ x x' v ∧ ConjugatePeriodLattice N (v N) (u N)
def LevelIndexedCoordinateFamily.analytic_set_comparison (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (B S : Set (complex_coordinate_condition D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.conjugate_orbit_condition σ u N x x'
end IsHypersurfacePresentation
namespace F
def CanonicalHeights_1 : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), (∀ γ, γ ∈ D.norm_kronecker_eq_mul M ↔ real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1) ∧
  ∀ γ, real_matrix_condition D.L D.y₀ γ → D.OrderedFamilyIso D (inv_height_bound_iff_mul_mem γ)
def lie_trace_nondegeneracy : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → (∃ N, D.subalgebra_compatibility U N) ∧ (∀ N, D.subalgebra_compatibility U N ↔ ∃ v, D.HomogeneousMetricData U N v) ∧
  (∃ a ∈ derivation_residue_set U, y - a ∈ derivation_residue_set (D.exists_common_valuation_denominator U)) ∧ D.lie_subspace_compatible (D.exists_common_valuation_denominator U) y ∧ D.SmallRangeSequence (D.subobject_of_weighted_submodule y) y ∧
  (∀ x ∈ D.X, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.dyadic_quadratic_valuation_bound U y ∧ D.root_algebra_compatibility (D.analytic_sequence_of_auxiliary_hypotheses U y) ∧
  ∀ N v, D.HomogeneousMetricData U N v → ∀ x ∈ D.X, D.weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) x ↔ D.lie_subspace_compatible U x
def polynomial_continuity_condition_17 : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, D.lie_subspace_compatible U x ∧ D.dyadic_quadratic_valuation_bound U x = D.dyadic_quadratic_valuation_bound U y) ∧
  (∀ U', D.lie_subspace_compatible U' y → D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y → D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound U' y ∧ (D.dyadic_quadratic_valuation_bound U' y ≤ D.dyadic_quadratic_valuation_bound U y → D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U' y)) ∧
  ∀ (O : Set (complex_coordinate_condition D.n ℝ)) (𝒳 : Set (Set (complex_coordinate_condition D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.lie_subspace_compatible U' y' ∧ S = D.analytic_sequence_of_auxiliary_hypotheses U' y') → O ∩ D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ S
def lie_normalizer_reduction_2 : Prop := ∀ (D : IsHypersurfacePresentation) U y, (D.lie_subspace_compatible U y → ∃ U₀ ≤ U, D.ultrafilter_bounded U₀ y ∧ D.analytic_sequence_of_auxiliary_hypotheses U₀ y = D.analytic_sequence_of_auxiliary_hypotheses U y) ∧
  (D.ultrafilter_bounded U y → (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, D.ultrafilter_bounded U x) ∧ D.aev_100 U = U ∧
    ∀ U' y', D.lie_subspace_compatible U' y' → D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y' → U ≤ U')
def small_range_lie_subspace_laws : Prop := ∀ (D : IsHypersurfacePresentation) U y, (D.SmallRangeSequence U y → (∀ x, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → D.SmallRangeSequence U x) ∧ D.sd y ≤ D.dyadic_quadratic_valuation_bound U y ∧
    ∀ x, D.lie_subspace_compatible U x → D.dyadic_quadratic_valuation_bound U x = D.dyadic_quadratic_valuation_bound U y → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) ∧
  (D.lie_subspace_compatible U y → D.SmallRangeSequence (U ⊔ D.subobject_of_weighted_submodule y) y ∧
    D.dyadic_quadratic_valuation_bound (U ⊔ D.subobject_of_weighted_submodule y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.subobject_of_weighted_submodule y) y) = D.sd y + D.dyadic_quadratic_valuation_bound U y)
def continuous_polynomial_condition_36 : Prop := ∀ (D D' : IsHypersurfacePresentation) α U y, D.OrderedFamilyIso D' α → D.lie_subspace_compatible U y → D'.lie_subspace_compatible (U.map α.mulVecLin) (exists_positive_trace_ratio α *ᵥ y) ∧
  (exists_positive_trace_ratio α).mulVec '' D.analytic_sequence_of_auxiliary_hypotheses U y = D'.analytic_sequence_of_auxiliary_hypotheses (U.map α.mulVecLin) (exists_positive_trace_ratio α *ᵥ y) ∧
  D'.dyadic_quadratic_valuation_bound (U.map α.mulVecLin) (exists_positive_trace_ratio α *ᵥ y) = D.dyadic_quadratic_valuation_bound U y ∧ D'.subobject_of_weighted_submodule (exists_positive_trace_ratio α *ᵥ y) = (D.subobject_of_weighted_submodule y).map α.mulVecLin ∧
  (D.ultrafilter_bounded U y → D'.ultrafilter_bounded (U.map α.mulVecLin) (exists_positive_trace_ratio α *ᵥ y))
def polynomial_continuity_condition_4 : Prop := ∀ D : IsHypersurfacePresentation, {y | D.complex_matrix_function_condition y}.Countable ∧ (∀ y ∈ D.X, D.complex_matrix_function_condition y ↔ D.sd y = 0) ∧
  ∀ U y, D.SmallRangeSequence U y → y ∈ closure {x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y | D.complex_matrix_function_condition x}
def multivariate_polynomial_hypothesis_2 : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ) N, 0 < c → {U | D.subalgebra_compatibility U N ∧ ∃ y, D.CompatibleValuationFamily P c y ∧ D.lie_subspace_compatible U y}.Finite
def multivariate_polynomial_data_condition : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ) U y, 0 < c → D.lie_subspace_compatible U y → (D.perturbed_intersection_bound (D.analytic_sequence_of_auxiliary_hypotheses U y) {x | D.CompatibleValuationFamily P c x}).Finite
def mv_polynomial_elimination_property : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → (∀ K ⊆ D.X, IsCompact K → (D.perturbed_intersection_bound (D.analytic_sequence_of_auxiliary_hypotheses U y) K).Finite) ∧
  ∀ M U' y', D.lie_subspace_compatible U' y' → D.analytic_sequence_of_auxiliary_hypotheses U' y' ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) → ∃ γ ∈ D.norm_kronecker_eq_mul M, D.analytic_sequence_of_auxiliary_hypotheses U' y' ⊆ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y
def exists_general_position_point_in_open : Prop := ∀ (D : IsHypersurfacePresentation) U y (O : Set (complex_coordinate_condition D.n ℝ)), D.lie_subspace_compatible U y → IsOpen O → (O ∩ D.analytic_sequence_of_auxiliary_hypotheses U y).Nonempty →
  ∃ x ∈ O, D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses U y) x
def uniformized_torsion_subgroup : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u, C.GaloisLevelCompatibility σ y y' u → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y'' u'',
  C.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) y'' u'' → ∃ β ∈ D.norm_kronecker_eq_mul 3, y'' = arithmeticAction_1 β y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u'' N * γ.1) (β.1 * u N)
def exists_dvd_of_box_dimension : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u M, C.GaloisLevelCompatibility σ y y' u → 0 < M → 3 ∣ M →
  SiegelGeometry.F.SubspaceCorrespondence D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ M)) (C.conjugate_orbit_condition σ u M)
def card_common_zeros_le_of_not_dvd : Prop := ∀ (D : IsHypersurfacePresentation) U y, ∀ β ∈ D.norm_kronecker_eq_mul 3, D.ultrafilter_bounded U y → arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U y →
  U.map (inv_height_bound_iff_mul_mem β).mulVecLin = U ∧ ∀ z ∈ D.exists_common_valuation_denominator U, inv_height_bound_iff_mul_mem β *ᵥ z = z
def vanishing_of_many_curve_points_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u U U', C.GaloisLevelCompatibility σ y y' u → FinitePrefixPermutation u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ h_arg_1029, FinitePrefixPermutation u U h_arg_1029 → FinitePrefixPermutation u U (U' ⊓ h_arg_1029)) ∧
  FinitePrefixPermutation u (D.aev_100 U) (D.aev_100 U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → FinitePrefixPermutation u (D.exists_common_valuation_denominator U) (D.exists_common_valuation_denominator U'))
def exists_small_kernel_vector_3 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ x' x u U y B, C.GaloisLevelCompatibility σ x' x u → D.lie_subspace_compatible U y → x' ∈ B → B ⊆ D.X → D.root_algebra_compatibility B →
  (∀ b ∈ B, ∃ z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y), C.conjugate_orbit_condition σ u 3 b z) →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, x ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧ C.analytic_set_comparison σ u B (arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y)
def curve_point_bound_3 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ x' x u U U' B, C.GaloisLevelCompatibility σ x' x u → D.ultrafilter_bounded U x → D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses U x) x →
  x' ∈ B → C.analytic_set_comparison σ u B (D.analytic_sequence_of_auxiliary_hypotheses U x) → D.ultrafilter_bounded U' x' → D.MonotoneSubadditiveFunctional B U' → FinitePrefixPermutation u U' U
def differential_continuity_condition_35 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u U, C.GaloisLevelCompatibility σ y y' u → D.ultrafilter_bounded U y → ∃ U', D.ultrafilter_bounded U' y' ∧
  FinitePrefixPermutation u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.dyadic_quadratic_valuation_bound U' y' = D.dyadic_quadratic_valuation_bound U y ∧ C.analytic_set_comparison σ u (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.analytic_sequence_of_auxiliary_hypotheses U' y')
def polynomial_reduction_condition_30 : Prop := ∀ (D D' : IsHypersurfacePresentation), ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily), ∃ P : E.LevelIndexedCoordinateFamily,
    ∀ σ x y u x' y' u', C.GaloisLevelCompatibility σ x y u → C'.GaloisLevelCompatibility σ x' y' u' → P.GaloisLevelCompatibility σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def siegel_uniformization_of_galois_compatibility : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) σ α y y' y'' u u'', D.OrderedFamilyIso D' α → C.GaloisLevelCompatibility σ y y' u →
  C'.GaloisLevelCompatibility σ (exists_positive_trace_ratio α *ᵥ y) y'' u'' → ∃ β, D.OrderedFamilyIso D' β ∧ ScaledFiltrationCompatibility u u'' α β ∧ y'' = exists_positive_trace_ratio β *ᵥ y'
def number_field_elimination_condition : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → ∃ α, D.OrderedFamilyIso D α ∧ exists_positive_trace_ratio α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) ∧ ∃ P : Polynomial ℂ, D.complex_structure_intertwine y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def dedekind_arithmetic_condition_68 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ α β y y' u, D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → exists_positive_trace_ratio α *ᵥ y = y → exists_positive_trace_ratio β *ᵥ y' = y' →
  C.GaloisLevelCompatibility σ y y' u → ScaledFiltrationCompatibility u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.exi_101 y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.exi_101 y').charpoly
def polynomial_elimination_condition_11 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u, C.GaloisLevelCompatibility σ y y' u → D.complex_matrix_function_condition y → D.complex_matrix_function_condition y' ∧ FinitePrefixPermutation u (D.subobject_of_weighted_submodule y) (D.subobject_of_weighted_submodule y')
def trace_ratio_polynomial_relation_condition : Prop := ∀ g, ∃ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) (π : SiegelGeometry.WittCoordinateLift g → complex_coordinate_condition D.n ℝ),
  (∀ A, SiegelGeometry.PlaceSpecialization A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ↔ ∃ B, ρ a = SiegelGeometry.exists_derivation_over_algebraic_extension B) ∧
  (∀ τ ∈ SiegelGeometry.exi_130 g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, SiegelGeometry.GaloisLevelCompatibility σ τ τ' v → SiegelGeometry.congruent_at_prime 3 (v 3) 1 →
    ∃ u, C.GaloisLevelCompatibility σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelGeometry.exists_derivation_over_algebraic_extension A = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → SiegelGeometry.exists_derivation_over_algebraic_extension B = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u N *ᵥ a)) →
      SiegelGeometry.congruent_at_prime N (v N * A) (B * v N)
def extension_polynomial_atlas_condition : Prop := indexed_box_principle fun D M _ _ θ => M = 3 → (∀ S, D.is_subalgebra_orbit_image S ↔ ∃ U y, D.SmallRangeSequence U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.is_subalgebra_orbit_image S ∧ p ∈ S} (D.witt_lift_neighborhood p) ∧ SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (D.witt_lift_neighborhood p) = D.sd p ∧
    ∀ N, D.bounded_witt_lifts (D.witt_lift_neighborhood p) N ↔ ∃ U, D.SmallRangeSequence U p ∧ D.dyadic_quadratic_valuation_bound U p = D.sd p ∧ D.subalgebra_compatibility U N
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ (D : IsHypersurfacePresentation) U U' N v (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ), D.PowerSeriesIntegralModel y → SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w) → complex_family_growth 1 (exists_uniform_residue_bound w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.HomogeneousMetricData U N v → D.SmallRangeSequence U (y 0) → D.lie_subspace_compatible U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.analytic_sequence_of_auxiliary_hypotheses U' (y 0) ∧ D.weighted_witt_matrix_condition (w t) (y t)) →
    complex_family_growth (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def adjoint_translation_formula : Prop := indexed_box_principle fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
  SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V → D.PowerSeriesIntegralModel y → SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w) → complex_family_growth 1 (exists_uniform_residue_bound w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.HomogeneousMetricData U N v → D.SmallRangeSequence U (y 0) → D.dyadic_quadratic_valuation_bound U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)) → SiegelGeometry.F.theta_locus_at D.X θ D.witt_lift_neighborhood V (y 0)
end F

end finite_scale_index
