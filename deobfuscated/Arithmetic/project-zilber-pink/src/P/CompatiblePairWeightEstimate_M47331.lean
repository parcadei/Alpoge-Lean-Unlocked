module

public import P.LocalSqErrorCutoffEstimate_M39656
import P.ExistsUltraproductSubmoduleMap_M95271

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M N : Fin_101.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem prime_power_smul_bounded :
    (core_of_compatible_pair p h j θ ϱ).z = filtration_eq_self_of_bounded (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).represents_ultralimit_scalar_action θ) :=
  (weighted_compatibility_of_core p h j θ ϱ).z
theorem compatible_core_weighted_matrix_1 {x} (hx : Mri_100.weighted_witt_matrix_condition n n' x) :
    Mri_100.weighted_witt_matrix_condition (core_of_compatible_pair p h j θ ϱ).z (core_of_compatible_pair p h j θ ϱ).z' x :=
  (weighted_compatibility_of_core p h j θ ϱ).the_104 hx
theorem compatible_pair_weight_estimate : Mri_100.weighted_witt_matrix_condition n n' (core_of_compatible_pair p h j θ ϱ).z ∧ Mri_100.weighted_witt_matrix_condition n n' (core_of_compatible_pair p h j θ ϱ).z' :=
  (weighted_compatibility_of_core p h j θ ϱ).local_derivation_defect_le
theorem compatible_core_weighted_matrix {u u'} (hu : Mri_100.compatible_ring_filtrations u u') (h₁ : Mri_100.weighted_witt_matrix_condition u u' n)
    (h₂ : Mri_100.weighted_witt_matrix_condition u u' n') :
    Mri_100.weighted_witt_matrix_condition u u' (core_of_compatible_pair p h j θ ϱ).z ∧ Mri_100.weighted_witt_matrix_condition u u' (core_of_compatible_pair p h j θ ϱ).z' :=
  (weighted_compatibility_of_core p h j θ ϱ).weighted_matrix_condition_both hu h₁ h₂
theorem measure_hom_comparison (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (h' : Mri_100.compatible_ring_filtrations (Fin_101.map_mem_cone_of_maps_generators φ hφ n) (Fin_101.map_mem_cone_of_maps_generators φ hφ n')) :
    (core_of_compatible_pair p h' j θ ϱ).z = Fin_101.map_mem_cone_of_maps_generators φ hφ (core_of_compatible_pair p h j θ ϱ).z ∧
      (core_of_compatible_pair p h' j θ ϱ).z' = Fin_101.map_mem_cone_of_maps_generators φ hφ (core_of_compatible_pair p h j θ ϱ).z' := by
  have hz : (core_of_compatible_pair p h' j θ ϱ).z = Fin_101.map_mem_cone_of_maps_generators φ hφ (core_of_compatible_pair p h j θ ϱ).z := by
    rw [prime_power_smul_bounded, prime_power_smul_bounded]
    exact (ultraproduct_order_transfer_scalar_action _ hφ _ _ _ _ _).symm
  refine ⟨hz, (weighted_compatibility_of_core p h' j θ ϱ).compatible_pair_unique ?_ ((map_weighted_matrix_condition φ hφ).2 (compatible_pair_weight_estimate h j θ ϱ).2)⟩
  exact hz ▸ (compatible_pair_map_iff φ hφ).2 (CoreHypotheses.adj_100 _)
theorem dist_prime_weight_le (hM : M.paired_integrals_eq_diagonal = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (core_of_compatible_pair p h j θ ϱ).z) n ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (core_of_compatible_pair p h j θ ϱ).z') n' ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (weighted_compatibility_of_core p h j θ ϱ).dist_le_of_approx_minimizers hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem dist_le_truncation_errors_add (h_arg_7201 : M.paired_integrals_eq_diagonal = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, Con_101.is_term_conditional_prod (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + dist y (y.prime_weight_bound_of_uniform_estimate A) + 2 * A * √η :=
  Mri_100.dist_le_truncation_errors hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem exists_uniform_place_threshold_1 (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β)
    (ξ : scalar_extension_condition_1 p M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_loc_3802 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ (e : weighted_atlas_transform.CoreHypotheses M) (c : Fin J → weighted_atlas_transform.CoreHypotheses M),
      (∀ S, Mri_100.filtration_pair_compatible_1 (α ⊞₂ β) (α' ⊞₂ β') S → Mri_100.filtration_pair_compatible_1 e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = filtration_eq_self_of_bounded R (κ • (α ⊞₂ β))) ∧
      (∀ i, CutoffFiltrationCompatibility e (c i) fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨h_loc_3802, J, blo_104, main⟩ := exists_projective_approximation_threshold (p := p) hM H hβ ξ hξ s hε
  exact ⟨h_loc_3802, J, blo_104, fun ϱ h_loc_1054 j => let ⟨e, c, κ, R, _, he, hc, mab_100⟩ := main ϱ h_loc_1054 j
    ⟨e, c, he.coo_107, ⟨κ, R, by rw [he.z, Mri_100.scalar_action_zero]⟩, hc, mab_100⟩⟩
theorem measure_preserving_pair_estimate (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β)
    (ξ : scalar_extension_condition_1 p M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K)
    (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β'))) (z : N.F)
    (hz : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_loc_3802 : ℕ, ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j θ' ϱ))) z - ε ≤
        matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j θ ϱ))) z := by
  obtain ⟨h_loc_3802, main⟩ := compatible_filtration_measure_transfer (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨h_loc_3802, fun ϱ h_loc_1054 j => (main ϱ h_loc_1054 j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end Ari_102.PrimeLocalAnalysis
