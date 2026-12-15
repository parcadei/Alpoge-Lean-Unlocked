module

public import P.BaseChangeCompatibility_M25091
public import P.ExistsUniformTestExpansion_M45001
public import P.ExistsResidueSpecialization_M45498
import P.PairingBinarySum_M67619
import P.ExistsIterateCloseToConstant_M31248

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily PrimeMeasureEstimates_3 PrimeMeasureBounds_5
private theorem tendsto_inv_succ_hyperfilter : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem equivariant_filtration_extension (S : ScaleStepHypotheses K (residue_linear_subgroup p)) {X : EquivariantVectorCovectorFamily S.src.a} {X' : EquivariantVectorCovectorFamily S.tgt.a}
    (hX : S.d.PrescribedLocalFactors X X')
    (z : S.tgt.M.F) (hz : Mri_100.weighted_witt_matrix_condition X'.V X'.V' z) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext S T) (Φ : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i) 0) (Ψ : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i).exists_dual_coordinate_expansion 0),
      Φ.Num_100 E.i ∧ matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (T.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) (E.i'.adjoint_sub_eq_smul_imaginary_unit z) ≤
        matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) (E.i'.adjoint_sub_eq_smul_imaginary_unit z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    exists_dual_filtration_families S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨h_loc_7675, hΦ⟩, -, hpos, h_loc_8305⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional E tendsto_inv_succ_hyperfilter Φ
  obtain ⟨h_loc_7724, -, ⟨h_arg_5957, hΨ⟩, -⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional (E.exists_residue_specialization (local_component_lifting p)) tendsto_inv_succ_hyperfilter Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← coordinate_restriction_dual_expansion]
  refine ⟨h_loc_7724, ⟨fun Z => hpos Z (pos · Z), fun Y => h_loc_8305 Y (var · Y)⟩, ?_⟩
  have exists_ring_maps_with_nilpotent_images : ultrafilter_bounded (hyperfilter ℕ) fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (Ψ n).sig :=
    h_arg_5957.ultrafilter_family_condition_congr fun n => Fin_101.map_preserves_theta_level _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, ultrafilter_bounded (hyperfilter ℕ) x →
      Tendsto (fun n => matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit (x n)) z) (hyperfilter ℕ)
        (𝓝 (matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (E.U.lim x)) (E.i'.adjoint_sub_eq_smul_imaginary_unit z))) :=
    fun hx => by
      rw [E.map_ultralimit hx, E.embedding_eq_constant_ultralimit]
      exact E.U'.tendsto_bilinear_form_1 (fun _ => S.tgt.one) (hx.ultrafilter_family_condition_congr fun n => theta_level_mul_imaginary_unit _ _) (ultrafilter_bounded.const z)
  have L := (lim exists_ring_maps_with_nilpotent_images).sub tendsto_inv_succ_hyperfilter
  rw [sub_zero, ← E.ultraproduct_action_eq_componentwise_map _ h_arg_5957] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim h_loc_7675) le
namespace LocalMatrixApproximation
variable (σ : LocalMatrixApproximation K p)
theorem square_eq_galois_weight {Y γ} (h : σ.BaseChangeCompatibility Y γ) : Y.S ^ 2 = γ.galois_weight_expression σ.B.m := by
  have hc : ∀ i k, theta_transformation_law (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, EquivariantVectorCovectorFamily.theta_transformation_refl]
  choose Φ _ _ local_derivation_defect_le _ using fun n : ℕ =>
    exists_uniform_test_expansion σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional E tendsto_inv_succ_hyperfilter Φ
  have sq := (σ.push E.toExt).tendsto_zero_of_le_finset_sum (h.push E.toExt) Φ' (hK σ.X (local_derivation_defect_le · 1) 2 le_rfl)
  rwa [coordinate_shift_preserves_space σ.S.src.one, FundamentalIntervalMeasure.map_preserves_index] at sq
private theorem constant_weight_kernel_comparison {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) (Φ : EquivariantFiltrationFamily (l • σ.X) 0)
    (Ψ : EquivariantFiltrationFamily (l • σ.exists_dual_coordinate_expansion.X) 0)
    (h : matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig))
        (σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0) ≤
      matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) (σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0)) :
    σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 := by
  obtain ⟨n1, -, -, h_le_1139, coordinate_eq_zero_of_single_mem_span⟩ := σ.frame_integrality_bound hl Φ
  obtain ⟨-, -, -, h_arg_14318, h_arg_12443⟩ := σ.exists_dual_coordinate_expansion.frame_integrality_bound (by simpa using hl) Ψ
  set γ := galois_weight_type.const (p := p) l
  have exists_uniform_valuation_bound_of_is_algebraic := norm_orthogonal_of_ne σ.B γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 zero_ne_one
  have exists_valuation_witnesses : σ.exists_dual_coordinate_expansion.B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 = σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 1 := by
    simp only [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame, derivation_lift_fst, associated_family_apply]
    exact binary_sum_comm _ _
  have e1 := (σ.B.kronecker_pair_compatible γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1).pairing_box_add_of_opposite (tensor_subspace_condition.norm_kronecker_eq_mul (fun δ => coordinate_eq_zero_of_single_mem_span δ 1 le_rfl) _ _).1
    (exists_uniform_valuation_bound_of_is_algebraic.norm_kronecker_eq_mul _ _).1
  rw [← h_le_1139, (exists_uniform_valuation_bound_of_is_algebraic.norm_kronecker_eq_mul _ _).2, add_zero] at e1
  rw [EquivariantSubobjectMap.map_action_1] at h
  change matrix_family_bilinear_form (σ.S.tgt.a.adjoint_sub_eq_smul_imaginary_unit _ (σ.exists_dual_coordinate_expansion.S.d.adjoint_sub_eq_smul_imaginary_unit Ψ.sig)) _ ≤ _ at h
  rw [h_arg_14318, exists_valuation_witnesses, involution_span_identity, exists_compatible_level_action] at h
  refine eq_of_sq_le_of_pairing_le (le_of_eq ?_) ?_
  · rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, n1, σ.square_eq_galois_weight (σ.base_change_compatibility_smul l), ← σ.B.sum_kernel_sq_eq_half_weight σ.S.tgt.one γ 0,
      FundamentalIntervalMeasure.norm_sq_eq_integral_weight_sub_sq, FundamentalIntervalMeasure.norm_sq_eq_integral_weight_sub_sq]
    congr 1
    ext
    ring
  · rw [matrix_family_pairing_comm, ← e1, matrix_family_pairing_comm]
    refine le_trans ?_ h
    rw [matrix_family_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_box_add_of_opposite _ _ _)
    rw [pairing_self_eq_norm_sq, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← exists_compatible_level_action, bilinear_form_invariant_1, matrix_family_pairing_comm, ← exists_valuation_witnesses]
    exact (tensor_subspace_condition.norm_kronecker_eq_mul (B := σ.exists_dual_coordinate_expansion.B) (fun δ => h_arg_12443 δ 1 le_rfl) _ _).2
theorem exists_scale_step_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Φ : EquivariantFiltrationFamily ((l • σ.X).coordinate_le_of_le E.i) 0), Φ.Num_100 E.i ∧
      T.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 := by
  set γ := galois_weight_type.const (p := p) l
  have hc := fun δ => (σ.B.local_sections_of_radial_contraction δ γ).congr ⟨rfl, rfl⟩ (σ.B.constant_frame_equiv_smul l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := equivariant_filtration_extension σ.S (σ.operator_relations_of_anticommutation.smul l) (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0)
    ((l • σ.X').compatible_vector_covector_pair.weighted_matrix_condition_add_2
      (by simpa [projective_line_vector_1, EquivariantVectorCovectorFamily.f] using ((hc γ.galois_weight_kernel).weighted_conditions_of_theta_law (0 : ZMod p)).2.1)
      ((hc γ.root_enumeration_certificate_at_scale_1).weighted_conditions_of_theta_law OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := exists_matching_filtration_family (coordinate_map_smul_1 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    exists_matching_filtration_family ((congrArg EquivariantVectorCovectorFamily.exists_dual_coordinate_expansion (coordinate_map_smul_1 E.i l σ.X)).trans (dual_expansion_smul l _)) Ψ
  have norm_kronecker_eq_mul : (σ.push E).B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0 = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0) := by
    rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.frame_coordinate_commutes]
    exact (map_binary_sum _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).constant_weight_kernel_comparison (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, norm_kronecker_eq_mul]; exact le)
private theorem integral_polynomial_extension_lemma {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.BaseChangeCompatibility G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, ScalarRetractionFamily (l • σ.X) (ε • G) Y₁ ∧ ScalarRetractionFamily (ε • G) Y₂ (l • σ.X) ∧
      σ.BaseChangeCompatibility Y₁ ((galois_weight_type.const l).add (γ.smul ε)) ∧ σ.BaseChangeCompatibility Y₂ ((galois_weight_type.const l).galois_weight_pairing (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PrimeIntegration_1.exists_lipschitz_remainder γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.base_change_compatibility_smul l).compat.symm
  have hG' : theta_transformation_law (ε • G) σ.X := by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.PrescribedLocalFactors (ε • G) (σ.B.frame_vanishing_and_independence (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.operator_relations_of_anticommutation.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have h_le_8309 := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, h_loc_1239⟩ :=
    (hG.smul ε).trans (by rw [EquivariantVectorCovectorFamily.smul_smul_1]; exact EquivariantVectorCovectorFamily.le_smul σ.X h_le_8309) hc.symm
  refine ⟨_, Y₂, box_scalar_retraction hc, h_loc_1239, ⟨((box_scalar_retraction hc).local_sections_of_radial_contraction hX hG').symm, ?_⟩,
    ⟨(h_loc_1239.theta_law_of_scalar_retraction_1 hG' hX).symm, ?_⟩⟩
  · exact (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation.pol_100 cG (box_scalar_retraction hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.evaluation_of_pole_order_neg_one (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation h_loc_1239 (σ.B.frame_pair_relation fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem scaled_filtration_base_change_bound {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) {G γ} (h : σ.BaseChangeCompatibility G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : Fin_101.{0} K} {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (i : AdmissibleActionHom σ.S.src.a a')
    (Φ : EquivariantFiltrationFamily ((l • σ.X).coordinate_le_of_le i) 0) (hΦ : Φ.Num_100 i) :
    Φ.equivariant_expansion_condition (G.coordinate_le_of_le i) 0 := by
  have hN : N.paired_integrals_eq_diagonal = 1 := (total_mass_eq_of_measure_map i.siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap).trans σ.S.src.one
  have hc : theta_transformation_law (G.coordinate_le_of_le i) ((l • σ.X).coordinate_le_of_le i) :=
    (transformation_law_reindex_iff i).2 (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * local_derivation_defect ((G.coordinate_le_of_le i).f 0) ((G.coordinate_le_of_le i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_quadratic_error (D := 4 * ((p + 1) * isi_100 ((G.coordinate_le_of_le i).f 0)) ^ 2)
      (galois_weight_of_admissible_scale σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.integral_polynomial_extension_lemma hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := relation_term_retraction_composition hN (coordinate_action_family s₁ i) (coordinate_action_family s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [coordinate_shift_preserves_space σ.S.src.one, coordinate_shift_preserves_space σ.S.src.one, coordinate_shift_preserves_space σ.S.src.one, σ.square_eq_galois_weight h₁, σ.square_eq_galois_weight h₂,
      σ.square_eq_galois_weight (σ.base_change_compatibility_smul l), coordinate_map_smul_1 i ε G, local_derivation_defect, EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.h, smul_family_apply, covector_eval_smul,
      matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, gauss_valuation_smul] at b
    rw [local_derivation_defect, EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := local_height_of_coordinate_data hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := pairing_binary_sum hc (by rw [(coordinate_vector_pair_eq G i).1]; exact hΦ.1 G.V)
    (by rw [(coordinate_vector_pair_eq G i).2]; exact hΦ.1 G.V')
  have o := compatible_pair_at (G.coordinate_le_of_le i) 0
  have h1 :=
    local_height_successor ((o.filtration_split_iff _).2 (le_antisymm (o.bilinear_le_adjoint_transform _) (by rw [local_derivation_defect] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact local_defect_nonpos h1
  · exact local_defect_nonpos h2
end LocalMatrixApproximation

end Ari_102.PrimeLocalAnalysis
