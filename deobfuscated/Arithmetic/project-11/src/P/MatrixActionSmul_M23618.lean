module

public import P.ExistsResidueSpecialization_M07125
public import P.ExistsBoundedIntegralRealization_M33384

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : AdmissibleSubobjectAction Γ M) (g : Γ)
theorem isometry_adjoint_action : Isometry (a.adjoint_sub_eq_smul_imaginary_unit g) := induced_map_isometry _ _
theorem bilinear_form_invariant_1 (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y
theorem integral_test_invariant_1 (x : M.F) : isi_100 (a.adjoint_sub_eq_smul_imaginary_unit g x) = isi_100 x := map_preserves_integral_test _ _ x
theorem involution_span_identity (x y : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y := map_binary_sum _ _ x y
theorem matrix_action_smul (t : ℝ≥0) (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (t • x) = t • a.adjoint_sub_eq_smul_imaginary_unit g x := map_cone_smul _ _ t x
theorem adjoint_preserves_finite_part (x : M.F) : (a.adjoint_sub_eq_smul_imaginary_unit g x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := cone_map_preserves_coordinate _ _ x
theorem weighted_condition_group_action {x y z : M.F} (h : Mri_100.weighted_witt_matrix_condition x y z) : Mri_100.weighted_witt_matrix_condition (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) (a.adjoint_sub_eq_smul_imaginary_unit g z) :=
  (map_weighted_matrix_condition _ _).2 h
end Action

theorem exists_basis_action_pair {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (h : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
theorem exists_auxiliary_of_orbit_approximation {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ ψ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms ![v] (by simpa using wed_100)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem extend_algebraically_independent_coordinates {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := exists_auxiliary_of_orbit_approximation wed_100
  exact (exists_basis_action_pair hψ h).imp fun _ hg => hg.1
theorem geodesic_functional_estimate {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ) (h₁ : φ u = 1)
    (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
theorem exists_chart_action_with_prescribed_pair {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0) (h : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := exists_auxiliary_of_orbit_approximation hj
  have h₂ : (φ - φ v • ψ) j = 1 := by simp [h₁, h0]
  refine geodesic_functional_estimate (φ := φ - φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
theorem exists_residue_pair_2 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s ∧ g.1 (e p 1) = projective_line_vector_1 t := by
  have h₁ : projective_functional t (projective_line_vector_1 s) ≠ 0 := fun h₀ => h (projective_pairing_eq_zero_iff.1 h₀).symm
  have h₂ : projective_functional s (projective_line_vector_1 t) ≠ 0 := fun h₀ => h (projective_pairing_eq_zero_iff.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := geodesic_functional_estimate (u := projective_line_vector_1 s) (v := projective_line_vector_1 t)
    ((projective_point_condition_2 t).smul (inv_ne_zero h₁)) ((projective_point_condition_2 s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [projective_pairing_eq_zero_iff]) (by simp [projective_pairing_eq_zero_iff]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
theorem rescale_invariant_form_ne_zero (ι : ℕ ↪ ℕ) {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : rescale_invariant_form ι v ≠ 0 :=
  fun h => wed_100 (up_injective_1 ι (h.trans (map_zero _).symm))
theorem ne_zero_of_chart_ne_zero {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ψ v ≠ 0) : v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
theorem zero_not_mem_range_embedding : 0 ∉ Set.range subsequence_embedding := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
@[simp] theorem residue_transform_basis_swap (i j n : ℕ) : (residue_elementary_transform p i j).1 (e p n) = e p (Equiv.swap i j n) := measure_relation_eq _ _ n
@[simp] theorem chart_swap_coordinate (i j n : ℕ) : chart_action_reindex (residue_elementary_transform p i j) (indexed_coordinate_functional p n) = indexed_coordinate_functional p (Equiv.swap i j n) :=
  chart_action_perm _ _ n

variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (G : EquivariantVectorCovectorFamily a)
theorem projective_action_equivariant (g : residue_linear_subgroup p) {v} (wed_100 : v ≠ 0) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.F (rescale_invariant_form subsequence_embedding v)) = G.F (rescale_invariant_form subsequence_embedding (g.1 v)) := by
  rw [G.equivariant_on_nonzero _ _ (rescale_invariant_form_ne_zero subsequence_embedding wed_100), reindex_apply_rescale]
theorem chart_action_equivariant_1 (g : residue_linear_subgroup p) {ψ} (hψ : etale_chart_condition p ψ) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.H (chart_condition_reindex subsequence_embedding ψ)) = G.H (chart_condition_reindex subsequence_embedding (chart_action_reindex g ψ)) := by
  rw [G.dual_equivariant _ _ (hψ.chart_condition_reindex subsequence_embedding), ← chart_action_reindex_comm]
theorem action_successor_eq_rescaled_form (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.f (i + 1)) = G.F (rescale_invariant_form subsequence_embedding (g.1 (e p i))) := by
  rw [← projective_action_equivariant G g (exponent_ne_zero_1 i), reindex_basis, subsequence_embedding_eq_succ]
theorem chart_action_coordinate_reindex (g : residue_linear_subgroup p) (i : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.h (i + 1)) = G.H (chart_condition_reindex subsequence_embedding (chart_action_reindex g (indexed_coordinate_functional p i))) := by
  rw [← chart_action_equivariant_1 G g (coordinate_functional_condition i), reindex_coordinate_functional, subsequence_embedding_eq_succ]
theorem reindex_fixes_origin (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.f 0) = G.f 0 := by
  rw [G.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), reindex_fixes_basis_outside_range subsequence_embedding g zero_not_mem_range_embedding]
theorem reindex_fixes_origin_1 (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.h 0) = G.h 0 :=
  (G.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg G.H (reindex_fixes_coordinate_outside_range subsequence_embedding g zero_not_mem_range_embedding))
theorem compatible_pair_at (i : ℕ) : Mri_100.compatible_ring_filtrations (G.f i) (G.h i) := G.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
theorem chart_condition_reindex_compatible {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (h : ψ v ≠ 0) :
    Mri_100.compatible_ring_filtrations (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) := G.compatible_pair_of_eval_ne_zero (hψ.chart_condition_reindex subsequence_embedding) (by rwa [reindex_chart_apply])
theorem rescale_inv_invariant {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ψ v ≠ 0) : G.F (rescale_invariant_form subsequence_embedding ((ψ v)⁻¹ • v)) = G.F (rescale_invariant_form subsequence_embedding v) := by
  rw [_root_.map_smul, G.map_smul_of_ne_zero _ _ (inv_ne_zero h)]
theorem local_height_of_ne {i j : ℕ} (h : i ≠ j) : G.local_height_condition_on_valuation_subring i (G.f j) :=
  G.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) (.inl (by simp [h]))
theorem _root_.Ari_102.PrimeLocalAnalysis.EquivariantVectorCovectorFamily.theta_transformation_law.local_height_of_distinct_indices {X : EquivariantVectorCovectorFamily a} (hc : X.theta_transformation_law G) {i j : ℕ} (h : j ≠ i) :
    G.local_height_condition_on_valuation_subring i (X.h j) := hc.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) (.inl (by simp [h]))

theorem constant_pairing_eq_zero (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.local_height_condition_on_valuation_subring (ι i) ξ)
    (ht : ∀ i, matrix_family_bilinear_form ξ (G.h (ι i)) = t) : t = 0 := by
  have h₁ : t ≤ 0 := lower_bound_nonpos (ξ := ξ) (fun n => (G.partial_sum_sq_eq_sq_mul_count ι n).2.le) fun i => by
    rw [matrix_family_pairing_comm, ht]
  have h₂ : -t ≤ 0 := lower_bound_nonpos (ξ := ξ) (fun n => (G.partial_sum_sq_eq_sq_mul_count ι n).1.le) fun i => by
    rw [matrix_family_pairing_comm, ← ht i, (compatible_pair_at G (ι i)).bilinear_form_eq_neg (hk i), neg_neg]
  linarith

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
