module

public import P.NumberFieldCoordinateConditions_M09897

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction G M}

theorem AdmissibleSubobjectAction.map_preserves_bilinear_form (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y

theorem AdmissibleSubobjectAction.adjoint_pairing_invariant_1 {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) (g : G) (x : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) u = matrix_family_bilinear_form x u := by
  rw [← a.map_preserves_bilinear_form g x u, hu]

theorem CentralComplementPair.exists_complement_of_equivariant (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) :
    ∃ (N : Fin_101.{0} K) (φ : M.toint_102.Hom N.toint_102)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A) (n n' : N.F),
      Mri_100.compatible_ring_filtrations n n' ∧ isi_100 n = isi_100 u ∧ (∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x)) ∧
        ∀ x, matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) n = -matrix_family_bilinear_form x u := by
  obtain ⟨N, φ, h, u', adj_100, the_104⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (binary_sum_comm _ _).trans adj_100, ?_, fun x t => (add_comm _ _).trans (the_104 x t), fun x => ?_⟩
  · rw [(norm_pairing_dist_of_sum_eq_zero adj_100).1, map_preserves_integral_test]
  · have := (adj_100.filtration_split_iff _).1 (the_104 x)
    rw [map_preserves_bilinear_form_1] at this
    linarith

theorem CentralComplementPair.pairing_direct_sum_le_add (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) (x y : M.F) :
    matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form x u + matrix_family_bilinear_form y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.exists_complement_of_equivariant hu
  have := pairing_box_add_of_opposite n (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) y)
  simp only [← map_binary_sum, matrix_family_pairing_comm n, e] at this
  linarith

theorem CentralComplementPair.nonempty_closed_convex_halfspace_1 (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) {t : ℝ} (ht : 0 ≤ t) :
    NonemptyClosedConvexSet {x | matrix_family_bilinear_form x u ≤ t} := by
  refine ⟨isClosed_le (continuous_bilinear_form_1.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.pairing_direct_sum_le_add hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← geodesic_eq_weighted_pair x y hs, bilinear_form_smul_left, bilinear_form_smul_left, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show matrix_family_bilinear_form x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show matrix_family_bilinear_form y u ≤ t from hy) hs.1
  change matrix_family_bilinear_form (exists_iterate_stable_prime_subset x y s) u ≤ t
  linarith
end Central

section branch_index_type
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

theorem elementary_transform_basis (i j : ℕ) : (residue_elementary_transform p i j).1 (e p i) = e p j := by
  rw [residue_elementary_transform, measure_relation_eq, Equiv.swap_apply_left]

theorem reindex_coordinate_functional_1 (i j : ℕ) : chart_action_reindex (residue_elementary_transform p i j) (indexed_coordinate_functional p i) = indexed_coordinate_functional p j := by
  rw [residue_elementary_transform, chart_action_perm, Equiv.swap_apply_left]

theorem EquivariantVectorCovectorFamily.elementary_transform_swap (X : EquivariantVectorCovectorFamily a) (n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) (X.f 0) = X.f n := by
  rw [X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), elementary_transform_basis]

theorem EquivariantVectorCovectorFamily.elementary_transform_swap_1 (X : EquivariantVectorCovectorFamily a) (n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) (X.h 0) = X.h n := by
  rw [X.dual_equivariant _ _ (coordinate_functional_condition 0)]
  exact congrArg X.H (reindex_coordinate_functional_1 0 n)

theorem residue_linear_subgroup.exists_residue_action_of_coordinate_one {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 wed_100)
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem EquivariantVectorCovectorFamily.separating_functional_nonpositive (X : EquivariantVectorCovectorFamily a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) :
    (∀ v ≠ 0, matrix_family_bilinear_form (X.F v) u ≤ 0) ∧ matrix_family_bilinear_form (X.h 0) u ≤ 0 := by
  have norm := fun n => X.partial_sum_sq_eq_sq_mul_count (Function.Embedding.refl ℕ) n
  refine ⟨fun v wed_100 => ?_, lower_bound_nonpos (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := residue_linear_subgroup.exists_residue_action_of_coordinate_one wed_100
    rw [← X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]
    refine lower_bound_nonpos (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.elementary_transform_swap n, AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]
  · rw [← X.elementary_transform_swap_1 n, AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]

variable {w : M.F} (hw : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) w = w)
include hw

theorem residue_action_eq_elementary {g : residue_linear_subgroup p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : chart_action_reindex g (indexed_coordinate_functional p 0) = indexed_coordinate_functional p n) :
    a.adjoint_sub_eq_smul_imaginary_unit g w = a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  obtain ⟨g', e⟩ := exists_residue_action_lift ((residue_elementary_transform p 0 n)⁻¹ * g)
    ((residue_elementary_transform p 0 n).1.symm_apply_eq.2 (h.trans (elementary_transform_basis 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((residue_elementary_transform p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (reindex_coordinate_functional_1 0 n) ((residue_elementary_transform p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (residue_elementary_transform p 0 n) g, AdmissibleSubobjectAction.action_mul_apply_1, ← e, hw]

theorem residue_transform_compatibility_1 {g : residue_linear_subgroup p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : chart_action_reindex g (indexed_coordinate_functional p m) = indexed_coordinate_functional p n) :
    a.adjoint_sub_eq_smul_imaginary_unit g (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 m) w) = a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  rw [← AdmissibleSubobjectAction.action_mul_apply_1]
  exact residue_action_eq_elementary hw ((congrArg g.1 (elementary_transform_basis 0 m)).trans h)
    ((congrArg (chart_action_reindex g) (reindex_coordinate_functional_1 0 m)).trans h')

theorem residue_transform_sequence_condition : sequence_condition fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := fun i j =>
  ⟨a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i j), induced_map_isometry _ _, map_cone_smul _ _, fun n =>
    residue_transform_compatibility_1 hw (measure_relation_eq _ _ n) (chart_action_perm _ _ n)⟩

theorem residue_action_on_limit (g : residue_linear_subgroup p) :
    a.adjoint_sub_eq_smul_imaginary_unit g (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w) = transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  refine (residue_transform_sequence_condition hw).fixed_of_eventually_fixed_isometry (induced_map_isometry _ _) ?_
  filter_upwards [g.2, residue_linear_subgroup.eventually_fixed_coordinate_functional g] with n h h' using residue_transform_compatibility_1 hw h h'

theorem fixed_of_elementary_action_limit {z : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) :
    matrix_family_bilinear_form z (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) w) ≤ matrix_family_bilinear_form z (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w) := by
  rw [matrix_family_pairing_comm z (transcendence_under_algebraic_extension _)]
  refine (residue_transform_sequence_condition hw).pairing_lower_bound ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n) = residue_elementary_transform p 1 (n + 1) := reindex_elementary_transform subsequence_embedding 0 n
  rw [← a.map_preserves_bilinear_form (residue_elementary_transform p 1 (n + 1)), residue_transform_compatibility_1 hw (elementary_transform_basis 1 _) (reindex_coordinate_functional_1 1 _), ← e, hz, matrix_family_pairing_comm]
end branch_index_type

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)

theorem EquivariantFiltrationFamily.adjoint_pairing_le_norm_mul (hc : CentralComplementPair a) (hΦ : Φ.UniformTestBounds ε) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) :
    matrix_family_bilinear_form Φ.block_diagonal_adjoint u ≤ ε * isi_100 u := by
  obtain ⟨hF, hH⟩ := X.separating_functional_nonpositive hu
  have h₀ : matrix_family_bilinear_form Φ.H₀ u ≤ ε * isi_100 u := by
    obtain ⟨N, φ, h, n, n', adj_100, norm, the_104, e⟩ := hc.exists_complement_of_equivariant hu
    have pos := hΦ N φ h n n' adj_100 the_104
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (basis_add_smul_ne_zero s))
    linarith
  have hb : matrix_family_bilinear_form Φ.b u ≤ ε * isi_100 u := by
    refine Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (hc.nonempty_closed_convex_halfspace_1 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (matrix_norm_nonneg u)))
      (.of_forall fun n => ?_)
    have e : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), elementary_transform_basis]
    rwa [Set.mem_ofPred_eq, ← e, AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]
  have := hc.pairing_direct_sum_le_add hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [bilinear_form_smul_left] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem EquivariantFiltrationFamily.residue_action_fixes_adjoint {ε' : ℝ} (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε') (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Ψ.block_diagonal_adjoint = Ψ.block_diagonal_adjoint := by
  have := Ψ.block_adjoint_fixed (local_component_lifting p g)
  rwa [AdmissibleSubobjectAction.filtration_map_comp, reindex_local_component, conjugate_matrix_action_involutive] at this

end Ari_102.PrimeLocalAnalysis
