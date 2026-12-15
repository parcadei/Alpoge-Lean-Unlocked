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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily PrimeMeasureEstimates_3 PrimeMeasureBounds_5
theorem equivariant_filtration_extension (S : ScaleStepHypotheses K (residue_linear_subgroup p)) {X : EquivariantVectorCovectorFamily S.src.a} {X' : EquivariantVectorCovectorFamily S.tgt.a} (hX : S.d.PrescribedLocalFactors X X')
    (z : S.tgt.M.F) (hz : Mri_100.weighted_witt_matrix_condition X'.V X'.V' z) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext S T) (Φ : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i) 0) (Ψ : EquivariantFiltrationFamily (X.coordinate_le_of_le E.i).exists_dual_coordinate_expansion 0), Φ.Num_100 E.i ∧
      matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (T.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) (E.i'.adjoint_sub_eq_smul_imaginary_unit z) ≤ matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) (E.i'.adjoint_sub_eq_smul_imaginary_unit z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    exists_dual_filtration_families S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨h_loc_7675, frame_equiv⟩, -, pos', var'⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional E hε Φ
  obtain ⟨Ψ₁, -, ⟨h_arg_5957, h_loc_9708⟩, -⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional (E.exists_residue_specialization (local_component_lifting p)) (X := X.exists_dual_coordinate_expansion) hε Ψ
  obtain ⟨h_loc_7724, h_arg_10963, -⟩ := exists_matching_filtration_family (coordinate_restriction_dual_expansion E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', h_loc_7724, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have h_loc_15857 : ultrafilter_bounded (Ultrafilter.of atTop) fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (Ψ n).sig :=
    h_arg_5957.ultrafilter_family_condition_congr fun n => by rw [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, Fin_101.map_mem_cone_of_maps_generators, Mri_100.filtration_map_level]
  have lim : ∀ {x : ℕ → S.src.M.F}, ultrafilter_bounded (Ultrafilter.of atTop) x → Tendsto (fun n => matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (E.U.lim x)) (E.i'.adjoint_sub_eq_smul_imaginary_unit z))) := fun hx => by
    rw [E.map_ultralimit hx, E.embedding_eq_constant_ultralimit]
    exact E.U'.tendsto_bilinear_form_1 (fun _ => S.tgt.one) (hx.ultrafilter_family_condition_congr fun n => theta_level_mul_imaginary_unit _ _) (ultrafilter_bounded.const z)
  have h := le_of_tendsto_of_tendsto' ((lim h_loc_15857).sub hε) (lim h_loc_7675) le
  rwa [sub_zero, ← E.ultraproduct_action_eq_componentwise_map _ h_arg_5957, ← frame_equiv, ← show h_loc_7724.sig = E.U.lim _ from h_arg_10963.trans h_loc_9708] at h
namespace LocalMatrixApproximation
variable (σ : LocalMatrixApproximation K p)
theorem square_eq_galois_weight {Y γ} (h : σ.BaseChangeCompatibility Y γ) : Y.S ^ 2 = γ.galois_weight_expression σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := equivariant_filtration_extension σ.S h.operator_relations_of_anticommutation 0
    (((σ.B.frame_vanishing_and_independence γ).compatible_vector_covector_pair.filtration_split_iff _).2 (by rw [bilinear_form_zero_left, bilinear_form_zero_left, add_zero]))
  have h₁ := (σ.push E).tendsto_zero_of_le_finset_sum (h.push E) Φ
    (local_defect_nonpos (local_height_of_coordinate_data (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [coordinate_shift_preserves_space σ.S.src.one, FundamentalIntervalMeasure.map_preserves_index] at h₁
private theorem constant_weight_kernel_comparison {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) (Ψ : EquivariantFiltrationFamily (l • σ.exists_dual_coordinate_expansion.X) 0)
    (h : matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) (σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0) ≤
      matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) (σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0)) :
    σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = σ.B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 := by
  set γ : galois_weight_type (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.frame_integrality_bound hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.exists_dual_coordinate_expansion.frame_integrality_bound (by rwa [FundamentalIntervalMeasure.dual_expansion_dimension]) Ψ
  have flip : ∀ δ δ', σ.exists_dual_coordinate_expansion.B.norm_kronecker_eq_mul δ δ' 1 = σ.B.norm_kronecker_eq_mul δ' δ 1 := fun δ δ' => by
    rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame, derivation_lift_fst, associated_family_apply, binary_sum_comm, FundamentalIntervalMeasure.norm_kronecker_eq_mul]
  have h₁ : matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Ψ.block_diagonal_adjoint) (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 1) = 0 :=
    flip _ _ ▸ (tensor_subspace_condition.norm_kronecker_eq_mul (fun δ => k₂ δ 1 le_rfl) γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel).2
  have h₂ : isi_100 (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0) ^ 2 ≤
      matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit (σ.S.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0) := by
    rw [σ.S.d.map_action_1, ← exists_compatible_level_action, bilinear_form_invariant_1, integral_test_invariant_1, show σ.S.d.adjoint_sub_eq_smul_imaginary_unit Ψ.sig = _ from e₂, flip, matrix_family_pairing_comm, ← pairing_self_eq_norm_sq]
    exact (zero_add _).ge.trans ((add_le_add_left ((matrix_family_pairing_comm _ _).trans h₁).ge _).trans (pairing_box_add_of_opposite _ _ _))
  obtain ⟨k₃, h₃⟩ := (norm_orthogonal_of_ne σ.B γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 zero_ne_one).norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel
  rw [e₁, matrix_family_pairing_comm (_ ⊞₂ _), (σ.B.kronecker_pair_compatible _ _ 1).pairing_box_add_of_opposite (tensor_subspace_condition.norm_kronecker_eq_mul (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    matrix_family_pairing_comm _ (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint)] at h
  refine eq_of_sq_le_of_pairing_le (le_of_eq ?_) (h₂.trans h)
  rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, n₁, σ.square_eq_galois_weight (σ.base_change_compatibility_smul l), ← (σ.B.kronecker_pair_compatible _ _ 0).witt_matrix_residue_comparison,
    σ.B.sum_kernel_sq_eq_half_weight σ.S.tgt.one]
theorem exists_scale_step_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Φ : EquivariantFiltrationFamily ((l • σ.X).coordinate_le_of_le E.i) 0), Φ.Num_100 E.i ∧
      T.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 := by
  set γ : galois_weight_type (p := p) := .const l
  have keep := fun δ => (σ.B.local_sections_of_radial_contraction δ γ).weighted_conditions_of_theta_law
  have hz : Mri_100.weighted_witt_matrix_condition (σ.B.frame_vanishing_and_independence γ).V (σ.B.frame_vanishing_and_independence γ).V' (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0) := (σ.B.frame_vanishing_and_independence γ).compatible_vector_covector_pair.weighted_matrix_condition_add_2
    (by simpa only [PrimeIntegration_1.projective_line_vector_zero] using (keep γ.galois_weight_kernel (0 : ZMod p)).2.1) (keep γ.root_enumeration_certificate_at_scale_1 OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := equivariant_filtration_extension σ.S (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation _ hz
  obtain ⟨Φ', h_loc_9510, h_loc_13366⟩ := exists_matching_filtration_family (coordinate_map_smul_1 E.i l σ.X) Φ
  obtain ⟨h_loc_7724, h_loc_15993, -⟩ := exists_matching_filtration_family ((congrArg EquivariantVectorCovectorFamily.exists_dual_coordinate_expansion (coordinate_map_smul_1 E.i l σ.X)).trans (dual_expansion_smul l _)) Ψ
  have norm_kronecker_eq_mul : (σ.push E).B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0 = E.i'.adjoint_sub_eq_smul_imaginary_unit (σ.B.norm_kronecker_eq_mul γ.galois_weight_kernel γ.root_enumeration_certificate_at_scale_1 0) := by
    rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.frame_coordinate_commutes]
    exact (map_binary_sum _ _ _ _).symm
  refine ⟨T, E, Φ, good, h_loc_13366 ▸ (σ.push E).constant_weight_kernel_comparison (by rwa [FundamentalIntervalMeasure.map_preserves_index]) Φ' h_loc_7724 ?_⟩
  rwa [norm_kronecker_eq_mul, h_loc_9510, h_loc_15993]
private theorem integral_polynomial_extension_lemma {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.BaseChangeCompatibility G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, ScalarRetractionFamily (l • σ.X) (ε • G) Y₁ ∧ ScalarRetractionFamily (ε • G) Y₂ (l • σ.X) ∧
      σ.BaseChangeCompatibility Y₁ ((galois_weight_type.const l).add (γ.smul ε)) ∧ σ.BaseChangeCompatibility Y₂ ((galois_weight_type.const l).galois_weight_pairing (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PrimeIntegration_1.exists_lipschitz_remainder γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : theta_transformation_law (ε • G) σ.X := by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.compat.symm.smul ε 1
  have total_degree_X_and_coeff_le_one := (σ.base_change_compatibility_smul l).compat.symm
  have c := h.compat.smul l ε
  have h_loc_9314 : σ.S.d.PrescribedLocalFactors (ε • G) (σ.B.frame_vanishing_and_independence (γ.smul ε)) := (h.operator_relations_of_anticommutation.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [EquivariantVectorCovectorFamily.smul_smul_1] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (le_smul σ.X h₁) c.symm
  exact ⟨_, Y₂, box_scalar_retraction c, s₂, ⟨((box_scalar_retraction c).local_sections_of_radial_contraction total_degree_X_and_coeff_le_one cG).symm,
      (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation.pol_100 h_loc_9314 (box_scalar_retraction c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.theta_law_of_scalar_retraction_1 cG total_degree_X_and_coeff_le_one).symm,
    h_loc_9314.evaluation_of_pole_order_neg_one (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation s₂ (PrimeIntegration_1.scalar_retraction_family_of_add_on_ico σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem scaled_filtration_base_change_bound {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) {G γ} (h : σ.BaseChangeCompatibility G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : Fin_101.{0} K} {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (i : AdmissibleActionHom σ.S.src.a a') (Φ : EquivariantFiltrationFamily ((l • σ.X).coordinate_le_of_le i) 0) (hΦ : Φ.Num_100 i) :
    Φ.equivariant_expansion_condition (G.coordinate_le_of_le i) 0 := by
  have := σ.B.fin
  have hN : N.paired_integrals_eq_diagonal = 1 := (total_mass_eq_of_measure_map i.siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap).trans σ.S.src.one
  have c : theta_transformation_law (G.coordinate_le_of_le i) ((l • σ.X).coordinate_le_of_le i) :=
    (transformation_law_reindex_iff i).2 (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.compat.symm.smul 1 l)
  have h₀ : local_derivation_defect ((G.coordinate_le_of_le i).f 0) ((G.coordinate_le_of_le i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (nonpos_of_quadratic_error (D := 4 * ((p + 1) * isi_100 ((G.coordinate_le_of_le i).f 0)) ^ 2)
      (galois_weight_of_admissible_scale σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.integral_polynomial_extension_lemma hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := relation_term_retraction_composition hN (coordinate_action_family s₁ i) (coordinate_action_family s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [coordinate_shift_preserves_space σ.S.src.one, coordinate_shift_preserves_space σ.S.src.one, coordinate_shift_preserves_space σ.S.src.one, σ.square_eq_galois_weight h₁, σ.square_eq_galois_weight h₂, σ.square_eq_galois_weight (σ.base_change_compatibility_smul l),
      coordinate_map_smul_1 i ε, local_derivation_defect, f, EquivariantVectorCovectorFamily.h, smul_family_apply, covector_eval_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, gauss_valuation_smul] at le
    rw [local_derivation_defect]
    linarith
  have hV : Mri_100.weighted_witt_matrix_condition (G.coordinate_le_of_le i).V (G.coordinate_le_of_le i).V' Φ.H₀ :=
    pairing_binary_sum c ((coordinate_vector_pair_eq G i).1 ▸ hΦ.1 _) ((coordinate_vector_pair_eq G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact local_defect_nonpos (local_height_successor ((compatible_pair_at _ 0).weighted_condition_of_is_compl (neg_nonpos.1 h₀)) hV)
  · exact local_defect_nonpos (local_height_of_coordinate_data c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end LocalMatrixApproximation

end Ari_102.PrimeLocalAnalysis
