module

public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.InfStepLeSumStep_M77897
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MeasureWeights
open MetricCone Had_100

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def filtration_relation (z b : Mri_100 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem prime_weight_bound_comparison (A : ℝ≥0) (x : Mri_100 L) : filtration_relation (x.prime_weight_bound_of_uniform_estimate A) x := fun a => by
  rw [Mri_100.truncated_filtration_step]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem filtration_relation.the_104 {z b n n' : Mri_100 L} (h : filtration_relation z b) (hn : Mri_100.compatible_ring_filtrations n n') (hb : Mri_100.weighted_witt_matrix_condition n n' b) :
    Mri_100.weighted_witt_matrix_condition n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.compatible_pair_lattice_closure.2.1, hn.compatible_pair_lattice_closure.1, hb t]

theorem filtration_pair_compatible_of_step {z z' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : Mri_100.filtration_pair_compatible_1 z z' A := by
  refine (h.com_101 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.is_compl_step_of_mass_zero ha).sup_eq_top, top_inf_eq]

theorem step_add_bounds {x : Mri_100 L} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) (y : Mri_100 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := Mri_100.inf_step_le_sum_step_1 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine Mri_100.convolution_step_le (z := y.represents_ultralimit_scalar_action B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem eq_of_compatible_weighted_pair_1 {z z' w : Mri_100 L} (h : Mri_100.compatible_ring_filtrations z z') (hw : Mri_100.compatible_ring_filtrations z w) (hk : Mri_100.weighted_witt_matrix_condition z z' w) : w = z' :=
  h.presentation_support_restriction hk h.weighted_matrix_self ((binary_sum_comm _ _).trans (hw.trans ((binary_sum_comm _ _).trans h).symm))

theorem dist_eq_of_weighted_compatibility {b b' z z' : Mri_100 L} (hb : Mri_100.compatible_ring_filtrations b b') (hz : Mri_100.compatible_ring_filtrations z z') (h : Mri_100.weighted_witt_matrix_condition b b' z')
    (h' : Mri_100.weighted_witt_matrix_condition z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.filtration_split_iff _).1 h
  have h₂ := (hz.filtration_split_iff _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, (norm_pairing_dist_of_sum_eq_zero hb).1, (norm_pairing_dist_of_sum_eq_zero hz).1, matrix_family_pairing_comm z b]
  rw [matrix_family_pairing_comm b z'] at h₂
  linarith

theorem prime_weight_mul {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : Mri_100 L) : (k • x).prime_weight_bound_of_uniform_estimate (k * A) = k • x.prime_weight_bound_of_uniform_estimate A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [Mri_100.smul_step_bounds hk, Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : Fin_101.{0} K}

theorem filtration_relation.bilinear_form_preserved (d : Fin_101.MeasurePreservingSubmoduleMap M N) {x b z : M.F} (h : filtration_relation z b)
    (hx : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b) : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit z) = matrix_family_bilinear_form x z := by
  have law : Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit b) = Mri_100.theta_add_two_smul x b := Mri_100.transfer_map_add _ _ _ hx
  have exists_bounded_block_normal_form : Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit z) = Mri_100.theta_add_two_smul x z := Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun s t => by
    rw [Mri_100.measure_upper_rectangle_eq_inf, d.step_eq_1, d.step_eq_1]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.top_valuation_decomposition, inf_top_eq, inf_top_eq]
      exact (d.rank_transport_eq Unit _).symm
    · rw [d.valuation_transfer_bot, inf_bot_eq, inf_bot_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
    · rw [← Mri_100.measure_upper_rectangle_eq_inf, ← law, Mri_100.measure_upper_rectangle_eq_inf, d.step_eq_1, d.step_eq_1]
  rw [Mri_100.independent_sum_matrix_estimate, Mri_100.independent_sum_matrix_estimate, exists_bounded_block_normal_form]

theorem filtration_relation.siegel_value_le_of_polynomial_map (d : Fin_101.MeasurePreservingSubmoduleMap M N) {b z : M.F} (h : filtration_relation z b) : filtration_relation (d.adjoint_sub_eq_smul_imaginary_unit z) (d.adjoint_sub_eq_smul_imaginary_unit b) := fun a => by
  rw [d.step_eq_1]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.top_valuation_decomposition Unit), .inr (.inl d.valuation_transfer_bot), .inr (.inr ⟨r, rfl⟩)]

theorem adjoint_pair_comparison (d : Fin_101.MeasurePreservingSubmoduleMap M N) {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (e : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') ≤ matrix_family_bilinear_form x x') :
    Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') :=
  sum_eq_zero_of_pairing_le_neg_sq (by rw [d.integral_test_invariant_2, d.integral_test_invariant_2, (norm_pairing_dist_of_sum_eq_zero h).1]) (by rw [d.integral_test_invariant_2, ← (norm_pairing_dist_of_sum_eq_zero h).2.1]; exact e)

section ThetaRelationEmbedding
variable {c : Fin_101.MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (h : Fin_101.CompatibleMeasureSubspaces c V V')
include h

theorem weighted_matrix_of_compatible_pair {x x' : M.F} (ho : Mri_100.compatible_ring_filtrations x x') (hk : Mri_100.weighted_witt_matrix_condition x x' V) : Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') ∧
    Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') (c.adjoint_sub_eq_smul_imaginary_unit V) ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have adj_100 : Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') :=
    c.compatible_pair_of_sections ho (h.germ_rigidity_of_local_constancy (by rw [zero, bilinear_form_zero_right, (ho.filtration_split_iff _).1 hk]))
  have local_derivation_defect_le := (transport_weighted_condition_and_pairings c adj_100 hk).1
  refine ⟨adj_100, local_derivation_defect_le, (adj_100.filtration_split_iff _).2 ?_⟩
  have h₁ := (h.adj_100.filtration_split_iff _).1 (h.the_104 x)
  have h₂ := (h.adj_100.filtration_split_iff _).1 (h.the_104 x')
  have h₃ := (adj_100.filtration_split_iff _).1 local_derivation_defect_le
  rw [matrix_family_pairing_comm V', matrix_family_pairing_comm V']
  rw [matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit V), matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit V)] at h₃
  linarith

theorem compatible_pair_projection {W : M.F} (ho : Mri_100.compatible_ring_filtrations V W) : c.adjoint_sub_eq_smul_imaginary_unit W = V' :=
  eq_of_compatible_weighted_pair_1 h.adj_100 (weighted_matrix_of_compatible_pair h ho ho.weighted_matrix_condition_self).1 (h.the_104 W)
end ThetaRelationEmbedding

end Ari_102.PrimeLocalAnalysis.MeasureWeights
