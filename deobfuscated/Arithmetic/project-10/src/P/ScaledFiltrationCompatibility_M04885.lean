module

public import P.BaseChangeCompatibility_M25091
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5

theorem adjoint_pairing_smul_identity {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (d : EquivariantSubobjectMap a b) {x x' z : M.F}
    (h : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x')) (hz : Mri_100.weighted_witt_matrix_condition x x' z) (t : ℝ≥0) :
    d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ t • x) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit x := by
  simp only [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit]
  rw [map_sum_of_pairing_le, adjoint_map_nnreal_smul]
  rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure ScaledFiltrationCompatibility (σ : LocalMatrixApproximation K p) (l : ℝ≥0) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  integrability_bound : measure_scale_condition p σ.B.m l
  block_diagonal_adjoint : σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0
  normalized_inverse_data_of_eval : σ.S.d.adjoint_sub_eq_smul_imaginary_unit u = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 (galois_weight_type.const l).galois_weight_kernel 0
  fixed : ∀ g, σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) u = u
  local_derivation_defect_le : σ.X.local_height_condition_on_valuation_subring 0 u
def polynomial_jet_condition {σ : LocalMatrixApproximation K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace ScaledFiltrationCompatibility
variable {σ : LocalMatrixApproximation K p} {l : ℝ≥0} {Φ : EquivariantFiltrationFamily (l • σ.X) 0} {u : σ.S.src.M.F} (h : ScaledFiltrationCompatibility σ l Φ u)
include h
theorem block_adjoint_compatibility : Mri_100.compatible_ring_filtrations (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit u) := by
  rw [h.block_diagonal_adjoint, h.normalized_inverse_data_of_eval]
  exact σ.B.kronecker_pair_compatible _ _ 0
theorem local_height_zero : (l • σ.X).local_height_condition_on_valuation_subring 0 u := (compatible_pair_at σ.X 0).weighted_matrix_condition_smul_1 h.local_derivation_defect_le l
omit h in
theorem local_height_block_adjoint (Φ : EquivariantFiltrationFamily (l • σ.X) 0) : (l • σ.X).local_height_condition_on_valuation_subring 0 Φ.block_diagonal_adjoint :=
  (compatible_pair_at _ 0).weighted_matrix_condition_add_2 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ Φ.local_derivation_defect_le).1 ((compatible_pair_at _ 0).weighted_matrix_condition_smul_2 (compatible_pair_at _ 0).weighted_matrix_self _)
theorem action_fixes_polynomial_jet (g : residue_linear_subgroup p) : σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (polynomial_jet_condition l u) = polynomial_jet_condition l u := by
  rw [polynomial_jet_condition, involution_span_identity, PrimeMeasureBounds_5.matrix_action_smul, h.fixed, reindex_fixes_origin_1]
theorem jet_action_compatibility : Mri_100.compatible_ring_filtrations (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := by
  have o : Mri_100.compatible_ring_filtrations (σ.S.d.adjoint_sub_eq_smul_imaginary_unit ((l • σ.X).f 0)) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit ((l • σ.X).h 0)) := (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation.the_104
  rw [← Φ.block_adjoint_identity, polynomial_jet_condition, adjoint_pairing_smul_identity _ o (local_height_block_adjoint Φ), adjoint_pairing_smul_identity _ o.symm h.local_height_zero.symm]
  exact (o.smul _).box h.block_adjoint_compatibility (o.weighted_matrix_condition_smul_1 (transport_weighted_condition_and_pairings _ o (local_height_block_adjoint Φ)).1 _)
    (o.weighted_matrix_condition_smul_1 (transport_weighted_condition_and_pairings _ o h.local_height_zero).1 _)
theorem compatible_pair_polynomial_jet : Mri_100.compatible_ring_filtrations Φ.b (polynomial_jet_condition l u) := compatible_of_image σ.S.d.toMeasurePreservingSubmoduleMap h.jet_action_compatibility
theorem jet_frame_compatibility (δ : galois_weight_type) : Mri_100.weighted_witt_matrix_condition (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) ((σ.B.frame_vanishing_and_independence δ).f 1) := by
  have o := compatible_pair_at (σ.B.frame_vanishing_and_independence δ) 1
  have operator_relations_of_anticommutation := (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation
  have kf : ∀ γ, (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 ((σ.B.frame_vanishing_and_independence γ).f 0) := fun γ =>
    (σ.B.local_sections_of_radial_contraction γ δ).weighted_condition_of_kernel_or_span (coordinate_functional_condition 1) (by simp) (exponent_ne_zero_1 0) (.inl (by simp))
  have linear_approximation_filter : ∀ γ, (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 ((σ.B.frame_vanishing_and_independence γ).h 0) := fun γ => (σ.B.local_sections_of_radial_contraction γ δ).local_height_of_distinct_indices _ zero_ne_one
  refine (exists_common_matrix_levels h.jet_action_compatibility o ?_ ?_).1
  · rw [← Φ.block_adjoint_identity, adjoint_pairing_smul_identity _ operator_relations_of_anticommutation.the_104 (local_height_block_adjoint Φ), h.block_diagonal_adjoint, ← operator_relations_of_anticommutation.1]
    exact o.weighted_matrix_condition_add_2 (o.weighted_matrix_condition_add_2 (kf _) (linear_approximation_filter _)) (o.weighted_matrix_condition_smul_2 (kf _) _)
  · rw [polynomial_jet_condition, adjoint_pairing_smul_identity _ operator_relations_of_anticommutation.the_104.symm h.local_height_zero.symm, h.normalized_inverse_data_of_eval, ← operator_relations_of_anticommutation.2]
    exact o.weighted_matrix_condition_add_2 (o.weighted_matrix_condition_add_2 (kf _) (linear_approximation_filter _)) (o.weighted_matrix_condition_smul_2 (linear_approximation_filter _) _)
theorem jet_weighted_matrix_condition {G : EquivariantVectorCovectorFamily σ.S.src.a} (hc : theta_transformation_law σ.X G) (hG : Φ.equivariant_expansion_condition G 0) (hu : G.local_height_condition_on_valuation_subring 1 u) :
    Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) (G.f 1) ∧ Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) (G.h 1) := by
  have hc' : theta_transformation_law (l • σ.X) G := by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using hc.smul l 1
  have o := compatible_pair_at G 1
  exact exists_common_matrix_levels h.compatible_pair_polynomial_jet o (Φ.local_height_succ hc' (hG 2 le_rfl) 0).1
    (o.weighted_matrix_condition_add_2 hu (o.weighted_matrix_condition_smul_2 (hc'.local_height_of_distinct_indices G zero_ne_one) _))
theorem jet_bilinear_nonneg {z : σ.S.src.M.F} (hf : matrix_family_bilinear_form z ((l • σ.X).f 0) = 0) (hh : matrix_family_bilinear_form z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ matrix_family_bilinear_form z Φ.block_diagonal_adjoint) (h₂ : 0 ≤ matrix_family_bilinear_form z u) : Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) z ∧ 0 ≤ matrix_family_bilinear_form z (polynomial_jet_condition l u) := by
  have h₃ := pairing_box_add_of_opposite z Φ.block_diagonal_adjoint ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := pairing_box_add_of_opposite z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.block_adjoint_identity, matrix_family_bilinear_form_smul_right, hf, mul_zero, add_zero] at h₃
  rw [matrix_family_bilinear_form_smul_right, hh, mul_zero, add_zero] at h₄
  exact ⟨h.compatible_pair_polynomial_jet.weighted_condition_of_is_compl (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem scale_step_pairing_estimate {T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : Ext (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) T)
    {c : EquivariantSubobjectMap (σ.S.src.a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) T.src.a} (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)))
    (hd : ∀ x, matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) ≤ matrix_family_bilinear_form x Φ.b →
      Mri_100.weighted_witt_matrix_condition (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x) → T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x)) :
    T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) = E.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.frame_integrality_bound h.integrability_bound Φ
  have o := h.jet_action_compatibility
  have polynomial_degree_bound_1 := h.jet_frame_compatibility (galois_weight_type.const l).bounded_sum_nat_ceil
  have trace_projected_ad_mul_ad : Mri_100.weighted_witt_matrix_condition (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) :=
    split ▸ o.weighted_matrix_condition_add_2 o.weighted_matrix_condition_self polynomial_degree_bound_1
  have e₁ := hd _ prod.le trace_projected_ad_mul_ad
  have e₂ : T.d.adjoint_sub_eq_smul_imaginary_unit (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := E.comm _
  have cyclotomic_exponents_compatible : matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀)) (T.d.adjoint_sub_eq_smul_imaginary_unit (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u))) = matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := by
    rw [e₁, e₂, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, o.bilinear_form_eq_neg trace_projected_ad_mul_ad, prod]
    exact ((hc.adj_100.bilinear_form_eq_neg (hc.the_104 _)).trans (congrArg _ (hc.independent_sum_matrix_estimate _))).symm
  refine (map_sum_of_pairing_le T.d.toMeasurePreservingSubmoduleMap cyclotomic_exponents_compatible.le).trans ?_
  change T.d.adjoint_sub_eq_smul_imaginary_unit _ ⊞₂ T.d.adjoint_sub_eq_smul_imaginary_unit _ = _
  rw [e₁, e₂, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, ← map_binary_sum, split, binary_sum_comm (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b), o.double_translate_eq_self polynomial_degree_bound_1]
  rfl

theorem exists_residue_operator_lift : ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) T) (Q : GradedOperatorExpansion T.src.a),
    (∀ v ≠ 0, T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) = E.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).F (rescale_invariant_form subsequence_embedding v))) ∧
    (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
    (∀ G, theta_transformation_law σ.X G → Φ.equivariant_expansion_condition G 0 → G.local_height_condition_on_valuation_subring 1 u → Q.equivariant_expansion_condition ((G.exists_residue_specialization subsequence_embedding).coordinate_le_of_le E.i)) ∧
    ∀ z, matrix_family_bilinear_form z ((l • σ.X).f 0) = 0 → matrix_family_bilinear_form z ((l • σ.X).h 0) = 0 → 0 ≤ matrix_family_bilinear_form z Φ.H₀ → 0 ≤ matrix_family_bilinear_form z Φ.block_diagonal_adjoint → 0 ≤ matrix_family_bilinear_form z u →
      0 ≤ matrix_family_bilinear_form (E.i.adjoint_sub_eq_smul_imaginary_unit z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, sta_101, hd⟩ :=
    exists_equivariant_scale_extension (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) Φ.b (polynomial_jet_condition l u) h.jet_action_compatibility Φ.subgroup_fixes_base h.action_fixes_polynomial_jet
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.exists_residue_operator_lift σ.S.src.one (σ.frame_integrality_bound h.integrability_bound Φ).1.le c hc fun g => by
    rw [← E.i.map_action_1, AdmissibleSubobjectAction.filtration_map_comp, h.action_fixes_polynomial_jet]
  refine ⟨T, E, Q, fun v wed_100 => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := extend_algebraically_independent_coordinates wed_100
    rw [← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), T.d.map_action_1, hQ, h.scale_step_pairing_estimate E hc hd, ← E.i'.map_action_1, AdmissibleSubobjectAction.filtration_map_comp, action_successor_eq_rescaled_form _ g 0]
  · obtain ⟨G', operator_relations_of_anticommutation, local_derivation_defect_le⟩ := hG G hK
    obtain ⟨kf, linear_approximation_filter⟩ := h.jet_weighted_matrix_condition hc' hK hu
    have lie_generators_eq_smul : c.adjoint_sub_eq_smul_imaginary_unit ((G.exists_residue_specialization subsequence_embedding).f 0) = E.i.adjoint_sub_eq_smul_imaginary_unit ((G.exists_residue_specialization subsequence_embedding).f 0) := sta_101 _ (by rwa [residue_mul_basis_eq_sum])
    have common_divisor_coordinates : c.adjoint_sub_eq_smul_imaginary_unit ((G.exists_residue_specialization subsequence_embedding).h 0) = E.i.adjoint_sub_eq_smul_imaginary_unit ((G.exists_residue_specialization subsequence_embedding).h 0) := sta_101 _ (by rwa [specialization_apply])
    rwa [GradedOperatorExpansion.equivariant_expansion_condition, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, operator_relations_of_anticommutation.1, operator_relations_of_anticommutation.2, lie_generators_eq_smul, common_divisor_coordinates] at local_derivation_defect_le
  · obtain ⟨exists_unimodular_congr_lower_bound_of_diag, h₃⟩ := h.jet_bilinear_nonneg hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (pairing_box_add_of_opposite _ _ _)
    · rw [← sta_101 z exists_unimodular_congr_lower_bound_of_diag]
      exact h₀.trans (bilinear_form_le_map c.toMeasurePreservingSubmoduleMap _ _)
    · rwa [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1]
end ScaledFiltrationCompatibility

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
