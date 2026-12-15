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

theorem AdmissibleSubobjectAction.map_preserves_bilinear_form (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y :=
  map_preserves_bilinear_form_1 _ _ x y

theorem AdmissibleSubobjectAction.adjoint_pairing_invariant_1 {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) (g : G) (x : M.F) :
    matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) u = matrix_family_bilinear_form x u := by
  rw [← a.map_preserves_bilinear_form g x u, hu]

theorem CentralComplementPair.exists_complement_of_equivariant (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) :
    ∃ (N : Fin_101.{0} K) (φ : M.toint_102.Hom N.toint_102)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A) (n n' : N.F),
      Mri_100.compatible_ring_filtrations n n' ∧ isi_100 n = isi_100 u ∧ (∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x)) ∧
        ∀ x, matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) n = -matrix_family_bilinear_form x u := by
  obtain ⟨N, φ, h, v, wed_100, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, Fin_101.map_mem_cone_of_maps_generators φ (h Unit) u, wed_100.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(norm_pairing_dist_of_sum_eq_zero wed_100).1, map_preserves_integral_test]
  · linarith [(wed_100.filtration_split_iff _).1 (hk x), map_preserves_bilinear_form_1 φ (h Unit) x u]

theorem CentralComplementPair.pairing_direct_sum_le_add (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) (x y : M.F) :
    matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form x u + matrix_family_bilinear_form y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.exists_complement_of_equivariant hu
  have hs := hn.pairing_add_of_complementary (hk x) (hk y)
  simp only [← map_binary_sum, matrix_family_pairing_comm n, hip] at hs
  linarith

theorem CentralComplementPair.nonempty_closed_convex_halfspace_1 (hc : CentralComplementPair a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) {t : ℝ}
    (ht : 0 ≤ t) : NonemptyClosedConvexSet {x | matrix_family_bilinear_form x u ≤ t} := by
  refine ⟨isClosed_le (by unfold matrix_family_bilinear_form isi_100; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [geodesic_eq_weighted_pair x y hs]
  refine (hc.pairing_direct_sum_le_add hu _ _).trans ?_
  rw [bilinear_form_smul_left, bilinear_form_smul_left, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section branch_index_type
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

theorem elementary_transform_basis (i j : ℕ) : (residue_elementary_transform p i j).1 (e p i) = e p j := by
  simp [residue_elementary_transform]

theorem reindex_coordinate_functional_1 (i j : ℕ) : chart_action_reindex (residue_elementary_transform p i j) (indexed_coordinate_functional p i) = indexed_coordinate_functional p j := by
  simp [residue_elementary_transform]

theorem EquivariantVectorCovectorFamily.elementary_transform_swap (X : EquivariantVectorCovectorFamily a) (n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) (X.f 0) = X.f n := by
  rw [X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), elementary_transform_basis]

theorem EquivariantVectorCovectorFamily.elementary_transform_swap_1 (X : EquivariantVectorCovectorFamily a) (n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) (X.h 0) = X.h n :=
  (X.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg X.H (reindex_coordinate_functional_1 0 n))

theorem residue_linear_subgroup.exists_residue_action_of_coordinate_one {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := exists_separating_linear_forms (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 wed_100)
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem EquivariantVectorCovectorFamily.separating_functional_nonpositive (X : EquivariantVectorCovectorFamily a) {u : M.F} (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) :
    (∀ v ≠ 0, matrix_family_bilinear_form (X.F v) u ≤ 0) ∧ matrix_family_bilinear_form (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, matrix_family_bilinear_form (X.F v) u = matrix_family_bilinear_form (X.f 0) u := fun v wed_100 => by
    obtain ⟨g, rfl⟩ := residue_linear_subgroup.exists_residue_action_of_coordinate_one wed_100
    rw [← X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]
  have hf := lower_bound_nonpos (fun n => (X.partial_sum_sq_eq_sq_mul_count (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (exponent_ne_zero_1 _)).ge
  refine ⟨fun v wed_100 => (hF v wed_100).trans_le hf, lower_bound_nonpos (ξ := u)
    (fun n => (X.partial_sum_sq_eq_sq_mul_count (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ matrix_family_bilinear_form (X.h i) u
  rw [← X.elementary_transform_swap_1 i, AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]

variable {w : M.F} (hw : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) w = w)
include hw

theorem residue_action_eq_elementary {g : residue_linear_subgroup p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : chart_action_reindex g (indexed_coordinate_functional p 0) = indexed_coordinate_functional p n) : a.adjoint_sub_eq_smul_imaginary_unit g w = a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  have fix : ∀ k : residue_linear_subgroup p, k.1 (e p 0) = e p 0 → chart_action_reindex k (indexed_coordinate_functional p 0) = indexed_coordinate_functional p 0 →
      a.adjoint_sub_eq_smul_imaginary_unit k w = w := fun k h₁ h₂ => (exists_residue_action_lift k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (residue_elementary_transform p 0 n * residue_elementary_transform p 0 n) (by simp [residue_elementary_transform, LinearEquiv.mul_apply])
    (by change chart_action_reindex (residue_elementary_transform p 0 n) (chart_action_reindex (residue_elementary_transform p 0 n) (indexed_coordinate_functional p 0)) = _; simp [residue_elementary_transform])
  have hg := fix (residue_elementary_transform p 0 n * g) (by simp [residue_elementary_transform, LinearEquiv.mul_apply, h])
    (by change chart_action_reindex (residue_elementary_transform p 0 n) (chart_action_reindex g (indexed_coordinate_functional p 0)) = _; rw [h']; simp [residue_elementary_transform])
  rw [AdmissibleSubobjectAction.action_mul_apply_1] at hs hg
  exact (induced_map_isometry _ _).injective (hg.trans hs.symm)

theorem residue_transform_compatibility_1 {g : residue_linear_subgroup p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : chart_action_reindex g (indexed_coordinate_functional p m) = indexed_coordinate_functional p n) :
    a.adjoint_sub_eq_smul_imaginary_unit g (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 m) w) = a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  rw [← AdmissibleSubobjectAction.action_mul_apply_1]
  exact residue_action_eq_elementary hw (by simp [residue_elementary_transform, LinearEquiv.mul_apply, h])
    (by change chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 0 m) (indexed_coordinate_functional p 0)) = _; simp [residue_elementary_transform, h'])

theorem residue_transform_sequence_condition : sequence_condition fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := fun i j =>
  ⟨a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i j), induced_map_isometry _ _, map_cone_smul _ _,
    fun _ => residue_transform_compatibility_1 hw (by simp [residue_elementary_transform]) (by simp [residue_elementary_transform])⟩

theorem residue_action_on_limit (g : residue_linear_subgroup p) :
    a.adjoint_sub_eq_smul_imaginary_unit g (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w) = transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w := by
  refine (residue_transform_sequence_condition hw).fixed_of_eventually_fixed_isometry (induced_map_isometry _ _) ?_
  filter_upwards [g.2, residue_linear_subgroup.eventually_fixed_coordinate_functional g] with n h₁ h₂
  exact residue_transform_compatibility_1 hw h₁ h₂

theorem fixed_of_elementary_action_limit {z : M.F} (hz : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) z = z) :
    matrix_family_bilinear_form z (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) w) ≤ matrix_family_bilinear_form z (transcendence_under_algebraic_extension fun n => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) w) := by
  rw [matrix_family_pairing_comm, matrix_family_pairing_comm z]
  refine (residue_transform_sequence_condition hw).pairing_lower_bound (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 k)) (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) w) =
      a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 (k + 1)) w :=
    residue_transform_compatibility_1 hw (by rw [reindex_elementary_transform]; simp [residue_elementary_transform]) (by rw [reindex_elementary_transform]; simp [residue_elementary_transform])
  change _ = matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 (k + 1)) w) z
  rw [← hk, ← AdmissibleSubobjectAction.map_preserves_bilinear_form a (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 k)) (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) w) z, hz]

end branch_index_type

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)

theorem EquivariantFiltrationFamily.adjoint_pairing_le_norm_mul (hc : CentralComplementPair a) (hΦ : Φ.UniformTestBounds ε) {u : M.F}
    (hu : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) : matrix_family_bilinear_form Φ.block_diagonal_adjoint u ≤ ε * isi_100 u := by
  obtain ⟨N, φ, h, n, n', hn, h_loc_6260, hk, hip⟩ := hc.exists_complement_of_equivariant hu
  have hX := X.separating_functional_nonpositive hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, h_loc_6260, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (basis_add_smul_ne_zero s)
  have hm : ∀ m, matrix_family_bilinear_form (Φ.H (e p m)) u ≤ ε * isi_100 u := fun m => by
    rw [← elementary_transform_basis 0 m, ← Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_pairing_invariant_1 hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : matrix_family_bilinear_form Φ.b u ≤ ε * isi_100 u :=
    Φ.exists_coordinate_basis_extension.limit_mem_closed_convex (hc.nonempty_closed_convex_halfspace_1 hu (mul_nonneg hε (matrix_norm_nonneg u))) (Eventually.of_forall hm)
  refine (hc.pairing_direct_sum_le_add hu _ _).trans ?_
  rw [bilinear_form_smul_left]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem EquivariantFiltrationFamily.residue_action_fixes_adjoint {ε' : ℝ} (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε') (g : residue_linear_subgroup p) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Ψ.block_diagonal_adjoint = Ψ.block_diagonal_adjoint := by
  have hΨ := Ψ.block_adjoint_fixed (local_component_lifting p g)
  rwa [AdmissibleSubobjectAction.filtration_map_comp, reindex_local_component, conjugate_matrix_action_involutive] at hΨ

end Ari_102.PrimeLocalAnalysis
