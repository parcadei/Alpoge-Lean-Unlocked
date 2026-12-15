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
theorem weighted_condition_group_action {x y z : M.F} (h : Mri_100.weighted_witt_matrix_condition x y z) :
    Mri_100.weighted_witt_matrix_condition (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) (a.adjoint_sub_eq_smul_imaginary_unit g z) := (map_weighted_matrix_condition _ _).2 h

end Action

theorem exists_basis_action_pair {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (h : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem exists_auxiliary_of_orbit_approximation {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ ψ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem extend_algebraically_independent_coordinates {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := exists_auxiliary_of_orbit_approximation wed_100
  exact (exists_basis_action_pair hψ h).imp fun _ => And.left
theorem geodesic_functional_estimate {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem exists_chart_action_with_prescribed_pair {j v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hj : j ≠ 0) (hψ : etale_chart_condition p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := exists_separating_linear_forms ![j, v] hind
  exact geodesic_functional_estimate (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem exists_residue_pair_2 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s ∧ g.1 (e p 1) = projective_line_vector_1 t := by
  have z : ∀ r, projective_functional r (projective_line_vector_1 (p := p) r) = 0 := fun r => projective_pairing_eq_zero_iff.2 rfl
  have hs : projective_functional t (projective_line_vector_1 (p := p) s) ≠ 0 := fun h' => h (projective_pairing_eq_zero_iff.1 h').symm
  have ht : projective_functional s (projective_line_vector_1 (p := p) t) ≠ 0 := fun h' => h (projective_pairing_eq_zero_iff.1 h')
  exact (geodesic_functional_estimate (u := projective_line_vector_1 s) (v := projective_line_vector_1 t)
    ((projective_point_condition_2 t).smul (inv_ne_zero hs)) ((projective_point_condition_2 s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem rescale_invariant_form_ne_zero (ι : ℕ ↪ ℕ) {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : rescale_invariant_form ι v ≠ 0 :=
  (map_ne_zero_iff _ (up_injective_1 ι)).2 wed_100
theorem ne_zero_of_chart_ne_zero {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem zero_not_mem_range_embedding : 0 ∉ Set.range subsequence_embedding := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem residue_transform_basis_swap (i j n : ℕ) : (residue_elementary_transform p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  measure_relation_eq _ _ n
@[simp] theorem chart_swap_coordinate (i j n : ℕ) :
    chart_action_reindex (residue_elementary_transform p i j) (indexed_coordinate_functional p n) = indexed_coordinate_functional p (Equiv.swap i j n) := chart_action_perm _ _ n

variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (G : EquivariantVectorCovectorFamily a)
theorem projective_action_equivariant (g : residue_linear_subgroup p) {v} (wed_100 : v ≠ 0) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.F (rescale_invariant_form subsequence_embedding v)) = G.F (rescale_invariant_form subsequence_embedding (g.1 v)) := by
  rw [G.equivariant_on_nonzero _ _ (rescale_invariant_form_ne_zero subsequence_embedding wed_100), reindex_apply_rescale]
theorem chart_action_equivariant_1 (g : residue_linear_subgroup p) {ψ} (hψ : etale_chart_condition p ψ) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.H (chart_condition_reindex subsequence_embedding ψ)) = G.H (chart_condition_reindex subsequence_embedding (chart_action_reindex g ψ)) :=
  (G.dual_equivariant _ _ (hψ.chart_condition_reindex subsequence_embedding)).trans (congrArg G.H (chart_action_reindex_comm subsequence_embedding g ψ))
theorem action_successor_eq_rescaled_form (g : residue_linear_subgroup p) (i : ℕ) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.f (i + 1)) = G.F (rescale_invariant_form subsequence_embedding (g.1 (e p i))) := by
  simpa only [reindex_basis, subsequence_embedding_eq_succ] using projective_action_equivariant G g (exponent_ne_zero_1 (p := p) i)
theorem chart_action_coordinate_reindex (g : residue_linear_subgroup p) (i : ℕ) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.h (i + 1)) = G.H (chart_condition_reindex subsequence_embedding (chart_action_reindex g (indexed_coordinate_functional p i))) := by
  simpa only [reindex_coordinate_functional, subsequence_embedding_eq_succ] using chart_action_equivariant_1 G g (coordinate_functional_condition (p := p) i)
theorem reindex_fixes_origin (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.f 0) = G.f 0 :=
  (G.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0)).trans (congrArg G.F (reindex_fixes_basis_outside_range subsequence_embedding g zero_not_mem_range_embedding))
theorem reindex_fixes_origin_1 (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (G.h 0) = G.h 0 :=
  (G.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg G.H (reindex_fixes_coordinate_outside_range subsequence_embedding g zero_not_mem_range_embedding))
theorem compatible_pair_at (i : ℕ) : Mri_100.compatible_ring_filtrations (G.f i) (G.h i) := G.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
theorem chart_condition_reindex_compatible {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hψ : etale_chart_condition p ψ) (h : ψ v ≠ 0) :
    Mri_100.compatible_ring_filtrations (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) := G.compatible_pair_of_eval_ne_zero (hψ.chart_condition_reindex subsequence_embedding) (by rwa [reindex_chart_apply])
theorem rescale_inv_invariant {v : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ψ v ≠ 0) :
    G.F (rescale_invariant_form subsequence_embedding ((ψ v)⁻¹ • v)) = G.F (rescale_invariant_form subsequence_embedding v) := by
  rw [map_smul, G.map_smul_of_ne_zero _ _ (inv_ne_zero h)]
theorem local_height_of_ne {i j : ℕ} (h : i ≠ j) : G.local_height_condition_on_valuation_subring i (G.f j) :=
  G.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) (.inl (by simp [h]))
theorem _root_.Ari_102.PrimeLocalAnalysis.EquivariantVectorCovectorFamily.theta_transformation_law.local_height_of_distinct_indices {X : EquivariantVectorCovectorFamily a} (hc : X.theta_transformation_law G)
    {i j : ℕ} (h : j ≠ i) : G.local_height_condition_on_valuation_subring i (X.h j) :=
  hc.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) (.inl (by simp [h]))
theorem constant_pairing_eq_zero (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.local_height_condition_on_valuation_subring (ι i) ξ)
    (ht : ∀ i, matrix_family_bilinear_form ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := lower_bound_nonpos (fun n => (G.partial_sum_sq_eq_sq_mul_count ι n).2.le) fun i => by
    rw [matrix_family_pairing_comm, ht]
  have down : -t ≤ 0 := lower_bound_nonpos (fun n => (G.partial_sum_sq_eq_sq_mul_count ι n).1.le) fun i => by
    linarith [(compatible_pair_at G (ι i)).bilinear_form_eq_neg (hk i), ht i, matrix_family_pairing_comm ξ (G.f (ι i))]
  linarith

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
