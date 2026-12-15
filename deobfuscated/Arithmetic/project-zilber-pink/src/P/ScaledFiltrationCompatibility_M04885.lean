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

theorem adjoint_pairing_smul_identity {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (d : EquivariantSubobjectMap a b)
    {x x' z : M.F} (h : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x')) (hz : Mri_100.weighted_witt_matrix_condition x x' z) (t : ℝ≥0) :
    d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ t • x) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit x := by
  have hk := transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap h hz
  have hle : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit z) (d.adjoint_sub_eq_smul_imaginary_unit (t • x)) ≤ matrix_family_bilinear_form z (t • x) := by
    rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hk.2.1]
  rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap hle, adjoint_map_nnreal_smul]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure ScaledFiltrationCompatibility (σ : LocalMatrixApproximation K p) (l : ℝ≥0) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  integrability_bound : measure_scale_condition p σ.B.m l
  block_diagonal_adjoint : σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0
  normalized_inverse_data_of_eval : σ.S.d.adjoint_sub_eq_smul_imaginary_unit u = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 (galois_weight_type.const l).galois_weight_kernel 0
  fixed : ∀ g, σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) u = u
  local_derivation_defect_le : σ.X.local_height_condition_on_valuation_subring 0 u
def polynomial_jet_condition {σ : LocalMatrixApproximation K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace ScaledFiltrationCompatibility
variable {σ : LocalMatrixApproximation K p} {l : ℝ≥0} {Φ : EquivariantFiltrationFamily (l • σ.X) 0} {u : σ.S.src.M.F} (h : ScaledFiltrationCompatibility σ l Φ u)
include h
theorem block_adjoint_compatibility : Mri_100.compatible_ring_filtrations (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit u) := by
  rw [h.block_diagonal_adjoint, h.normalized_inverse_data_of_eval]
  exact σ.B.kronecker_pair_compatible _ _ 0

theorem local_height_zero : (l • σ.X).local_height_condition_on_valuation_subring 0 u :=
  (compatible_pair_at σ.X 0).weighted_matrix_condition_smul_1 h.local_derivation_defect_le l

omit h in
theorem local_height_block_adjoint (Φ : EquivariantFiltrationFamily (l • σ.X) 0) : (l • σ.X).local_height_condition_on_valuation_subring 0 Φ.block_diagonal_adjoint := by
  have ho := compatible_pair_at (l • σ.X) 0
  exact ho.weighted_matrix_condition_add_2 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ Φ.local_derivation_defect_le).1 (ho.weighted_matrix_condition_smul_2 ho.weighted_matrix_self _)

omit h in
private theorem local_height_smul {z : σ.S.src.M.F} (hz : (l • σ.X).local_height_condition_on_valuation_subring 0 z) :
    (l • σ.X').local_height_condition_on_valuation_subring 0 (σ.S.d.adjoint_sub_eq_smul_imaginary_unit z) := by
  have hc := σ.operator_relations_of_anticommutation.smul l
  show Mri_100.weighted_witt_matrix_condition ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit z)
  rw [hc.1, hc.2]
  exact (transport_weighted_condition_and_pairings σ.S.d.toMeasurePreservingSubmoduleMap hc.the_104 hz).1

private theorem action_adjoint_expansion :
    σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b = σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u) = σ.S.d.adjoint_sub_eq_smul_imaginary_unit u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.operator_relations_of_anticommutation.smul l
  have hb := (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ Φ.local_derivation_defect_le).1
  have ho := compatible_pair_at (l • σ.X') 0
  rw [EquivariantFiltrationFamily.block_diagonal_adjoint, polynomial_jet_condition, adjoint_pairing_smul_identity σ.S.d hc.the_104.symm hb.symm, ← hc.2,
    adjoint_pairing_smul_identity σ.S.d hc.the_104.symm h.local_height_zero.symm, ← hc.2,
    (ho.symm.smul _).double_translate_eq_self (ho.weighted_matrix_condition_smul_1 (local_height_smul hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem action_fixes_polynomial_jet (g : residue_linear_subgroup p) : σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (polynomial_jet_condition l u) = polynomial_jet_condition l u := by
  rw [polynomial_jet_condition, PrimeMeasureBounds_5.involution_span_identity, PrimeMeasureBounds_5.matrix_action_smul, h.fixed, PrimeMeasureBounds_5.reindex_fixes_origin_1]

theorem jet_action_compatibility : Mri_100.compatible_ring_filtrations (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := by
  have ho := compatible_pair_at (l • σ.X') 0
  rw [h.action_adjoint_expansion.1, h.action_adjoint_expansion.2]
  exact (ho.smul _).box h.block_adjoint_compatibility (ho.weighted_matrix_condition_smul_1 (local_height_smul (local_height_block_adjoint Φ)) _)
    (ho.weighted_matrix_condition_smul_1 (local_height_smul h.local_height_zero) _)

theorem compatible_pair_polynomial_jet : Mri_100.compatible_ring_filtrations Φ.b (polynomial_jet_condition l u) := compatible_of_image σ.S.d.toMeasurePreservingSubmoduleMap h.jet_action_compatibility

theorem jet_frame_compatibility (δ : galois_weight_type) :
    Mri_100.weighted_witt_matrix_condition (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) ((σ.B.frame_vanishing_and_independence δ).f 1) := by
  have hP := compatible_pair_at (σ.B.frame_vanishing_and_independence δ) 1
  have kf : ∀ γ, (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 ((σ.B.frame_vanishing_and_independence γ).f 0) := fun γ =>
    (σ.B.local_sections_of_radial_contraction γ δ).weighted_condition_of_kernel_or_span (coordinate_functional_condition 1) (by simp) (exponent_ne_zero_1 0) (.inl (by simp))
  have linear_approximation_filter : ∀ γ, (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 ((σ.B.frame_vanishing_and_independence γ).h 0) := fun γ =>
    (σ.B.local_sections_of_radial_contraction γ δ).local_height_of_distinct_indices _ (by norm_num)
  have el := σ.B.constant_frame_equiv_smul l
  have kl : (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) :=
    ((σ.frame_integrality_bound h.integrability_bound Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) := by
    rw [h.action_adjoint_expansion.1, ← el.1]
    exact hP.weighted_matrix_condition_add_2 kl (hP.weighted_matrix_condition_smul_2 (kf (galois_weight_type.const l)) _)
  have k₂ : (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring 1 (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := by
    rw [h.action_adjoint_expansion.2, ← el.2, h.normalized_inverse_data_of_eval, FundamentalIntervalMeasure.norm_kronecker_eq_mul]
    exact hP.weighted_matrix_condition_add_2 (hP.weighted_matrix_condition_add_2 (kf (galois_weight_type.const l).root_enumeration_certificate_at_scale_1) (linear_approximation_filter (galois_weight_type.const l).galois_weight_kernel))
      (hP.weighted_matrix_condition_smul_2 (linear_approximation_filter (galois_weight_type.const l)) _)
  exact (exists_common_matrix_levels h.jet_action_compatibility hP k₁ k₂).1

theorem jet_weighted_matrix_condition {G : EquivariantVectorCovectorFamily σ.S.src.a} (hc : theta_transformation_law σ.X G) (hG : Φ.equivariant_expansion_condition G 0)
    (hu : G.local_height_condition_on_valuation_subring 1 u) :
    Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) (G.f 1) ∧ Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) (G.h 1) := by
  have ho := compatible_pair_at G 1
  have analytic_growth_bound_of_local_estimates : G.local_height_condition_on_valuation_subring 1 Φ.b := by
    simpa using ((EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ hG).2 (e p 0) (indexed_coordinate_functional p 0) (coordinate_functional_condition 0) (by simp)).1
  have norm_lt_one_of_trace_bounds : G.local_height_condition_on_valuation_subring 1 (polynomial_jet_condition l u) :=
    ho.weighted_matrix_condition_add_2 hu (ho.weighted_matrix_condition_smul_2 (ho.weighted_matrix_condition_smul_2 (hc.local_height_of_distinct_indices G zero_ne_one) l) _)
  exact exists_common_matrix_levels h.compatible_pair_polynomial_jet ho analytic_growth_bound_of_local_estimates norm_lt_one_of_trace_bounds

theorem jet_bilinear_nonneg {z : σ.S.src.M.F} (hf : matrix_family_bilinear_form z ((l • σ.X).f 0) = 0)
    (hh : matrix_family_bilinear_form z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ matrix_family_bilinear_form z Φ.block_diagonal_adjoint) (h₂ : 0 ≤ matrix_family_bilinear_form z u) : Mri_100.weighted_witt_matrix_condition Φ.b (polynomial_jet_condition l u) z ∧ 0 ≤ matrix_family_bilinear_form z (polynomial_jet_condition l u) := by
  have ho := compatible_pair_at (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).double_translate_eq_self
    (ho.weighted_matrix_condition_smul_1 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ Φ.local_derivation_defect_le).1 _).symm
  have i₁ := pairing_box_add_of_opposite z Φ.block_diagonal_adjoint ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := pairing_box_add_of_opposite z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [EquivariantFiltrationFamily.block_diagonal_adjoint] at h₁ i₁
  rw [e, matrix_family_bilinear_form_smul_right, hf] at i₁
  rw [matrix_family_bilinear_form_smul_right, hh, ← polynomial_jet_condition] at i₂
  exact ⟨h.compatible_pair_polynomial_jet.weighted_condition_of_is_compl (by linarith), by linarith⟩

theorem scale_step_pairing_estimate {T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : Ext (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) T)
    {c : EquivariantSubobjectMap (σ.S.src.a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) T.src.a}
    (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)))
    (hd : ∀ x, matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) ≤ matrix_family_bilinear_form x Φ.b →
      Mri_100.weighted_witt_matrix_condition (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x) →
        T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.S.d.adjoint_sub_eq_smul_imaginary_unit x)) :
    T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) = E.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.frame_integrality_bound h.integrability_bound Φ
  have ho := h.jet_action_compatibility
  have weighted_coefficient_identity_1 := h.jet_frame_compatibility (galois_weight_type.const l).bounded_sum_nat_ceil
  have trace_projected_ad_mul_ad := ho.weighted_matrix_condition_add_2 ho.weighted_matrix_condition_self weighted_coefficient_identity_1
  rw [← hH] at trace_projected_ad_mul_ad
  have e₁ := hd Φ.H₀ hip.le trace_projected_ad_mul_ad
  have e₂ : T.d.adjoint_sub_eq_smul_imaginary_unit (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := E.comm _
  have a₁ := hc.adj_100.bilinear_form_eq_neg (hc.the_104 Φ.H₀)
  rw [hc.independent_sum_matrix_estimate] at a₁
  have hle : matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀)) (T.d.adjoint_sub_eq_smul_imaginary_unit (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u))) ≤
      matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) := by
    rw [e₁, e₂, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, ho.bilinear_form_eq_neg trace_projected_ad_mul_ad, hip]
    exact a₁.ge
  refine (map_sum_of_pairing_le T.d.toMeasurePreservingSubmoduleMap hle).trans ?_
  show T.d.adjoint_sub_eq_smul_imaginary_unit _ ⊞₂ T.d.adjoint_sub_eq_smul_imaginary_unit _ = _
  rw [e₁, e₂, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, ← map_binary_sum, hH, binary_sum_comm (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b),
    ho.double_translate_eq_self weighted_coefficient_identity_1]

theorem exists_residue_operator_lift :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) T) (Q : GradedOperatorExpansion T.src.a),
    (∀ v ≠ 0, T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) = E.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).F (rescale_invariant_form subsequence_embedding v))) ∧
    (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
    (∀ G, theta_transformation_law σ.X G → Φ.equivariant_expansion_condition G 0 → G.local_height_condition_on_valuation_subring 1 u → Q.equivariant_expansion_condition ((G.exists_residue_specialization subsequence_embedding).coordinate_le_of_le E.i)) ∧
    ∀ z, matrix_family_bilinear_form z ((l • σ.X).f 0) = 0 → matrix_family_bilinear_form z ((l • σ.X).h 0) = 0 → 0 ≤ matrix_family_bilinear_form z Φ.H₀ → 0 ≤ matrix_family_bilinear_form z Φ.block_diagonal_adjoint →
      0 ≤ matrix_family_bilinear_form z u → 0 ≤ matrix_family_bilinear_form (E.i.adjoint_sub_eq_smul_imaginary_unit z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    exists_equivariant_scale_extension (σ.S.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) Φ.b (polynomial_jet_condition l u) h.jet_action_compatibility Φ.subgroup_fixes_base h.action_fixes_polynomial_jet
  obtain ⟨Q, hQ, -, h_loc_6437, -, h_ne_zero_1097⟩ := EquivariantFiltrationFamily.exists_residue_operator_lift Φ σ.S.src.one (σ.frame_integrality_bound h.integrability_bound Φ).1.le
    c hc fun g => (E.i.map_action_1 g _).symm.trans (congrArg E.i.adjoint_sub_eq_smul_imaginary_unit (h.action_fixes_polynomial_jet g))
  have h0 : T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F (e p 0)) = E.i'.adjoint_sub_eq_smul_imaginary_unit ((σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) := by
    rw [hQ]
    exact h.scale_step_pairing_estimate E hc hd
  refine ⟨T, E, Q, fun v wed_100 => ?_, h_loc_6437, fun G combine_polynomial_atlases hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := PrimeMeasureBounds_5.extend_algebraically_independent_coordinates wed_100
    rw [← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), EquivariantSubobjectMap.map_action_1, h0, ← AdmissibleActionHom.map_action_1]
    congr 1
    exact PrimeMeasureBounds_5.action_successor_eq_rescaled_form _ g 0
  · obtain ⟨G', h_loc_3012, h_loc_4582⟩ := h_ne_zero_1097 G hG
    obtain ⟨k₁, k₂⟩ := h.jet_weighted_matrix_condition combine_polynomial_atlases hG hu
    rw [GradedOperatorExpansion.equivariant_expansion_condition, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, h_loc_3012.1, h_loc_3012.2,
      hci ((G.exists_residue_specialization subsequence_embedding).f 0) (by rw [EquivariantVectorCovectorFamily.residue_mul_basis_eq_sum]; simpa using k₁),
      hci ((G.exists_residue_specialization subsequence_embedding).h 0) (by rw [EquivariantVectorCovectorFamily.specialization_apply]; simpa using k₂)] at h_loc_4582
    exact h_loc_4582
  · obtain ⟨exists_unimodular_congr_lower_bound_of_diag, nz⟩ := h.jet_bilinear_nonneg hf hh hbl hu
    rw [hQ, ← hci z exists_unimodular_congr_lower_bound_of_diag]
    have i₁ := pairing_box_add_of_opposite (c.adjoint_sub_eq_smul_imaginary_unit z) (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u))
    have i₂ : matrix_family_bilinear_form z Φ.H₀ ≤ matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit z) (c.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) := bilinear_form_le_map c.toMeasurePreservingSubmoduleMap z Φ.H₀
    have i₃ : matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit z) (E.i.adjoint_sub_eq_smul_imaginary_unit (polynomial_jet_condition l u)) = matrix_family_bilinear_form z (polynomial_jet_condition l u) := by
      rw [hci z exists_unimodular_congr_lower_bound_of_diag]
      exact map_preserves_bilinear_form_1 _ _ _ _
    linarith

end ScaledFiltrationCompatibility

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
