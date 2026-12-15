module

public import P.IntegralPolynomialExtensionLemma_M77164
public import P.NonemptyFundamentalIntervalMeasure_M02777
import P.MatrixActionSmul_M23618
import P.BilinearFormFiltrationBound_M85987
import P.ScaledFiltrationCompatibility_M04885
import P.MatrixFamilyPairingNonneg_M43612
import P.IsUnitOfInvertibleChange_M45347

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
namespace LocalMatrixApproximation
variable (σ : LocalMatrixApproximation K p)
def equivariant_family_condition (G : EquivariantVectorCovectorFamily σ.S.src.a) : Prop := ∃ (γ : galois_weight_type (p := p)) (C : ℝ≥0), σ.BaseChangeCompatibility G γ ∧ Le G (C • σ.X)
theorem equivariant_family_self : σ.equivariant_family_condition σ.X :=
  ⟨.const 1, 1, by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using σ.base_change_compatibility_smul 1, by rw [EquivariantVectorCovectorFamily.one_smul_family]; exact Le.exists_root_reflection_matrix _⟩
theorem equivariant_family_condition.push {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) {T} (E : Ext σ.S T) : (σ.push E).equivariant_family_condition (G.coordinate_le_of_le E.i) :=
  let ⟨γ, C, is_unit_of_invertible_change, le⟩ := h
  ⟨γ, C, is_unit_of_invertible_change.push E, coordinate_map_smul_1 E.i C σ.X ▸ le.coordinate_le_of_le E.i⟩
theorem equivariant_family_condition.exists_dual_coordinate_expansion {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) : σ.exists_dual_coordinate_expansion.equivariant_family_condition G.exists_dual_coordinate_expansion :=
  let ⟨γ, C, is_unit_of_invertible_change, le⟩ := h
  ⟨γ, C, is_unit_of_invertible_change.exists_dual_coordinate_expansion, dual_expansion_smul C σ.X ▸ le.exists_dual_coordinate_expansion⟩
omit [IsAlgClosed K] in
private theorem equivariant_family_condition.local_sections_of_radial_contraction {σ : LocalMatrixApproximation K p} {G} (h : σ.equivariant_family_condition G) : theta_transformation_law σ.X G :=
  let ⟨_, _, is_unit_of_invertible_change, _⟩ := h
  is_unit_of_invertible_change.compat
private theorem push_constant_weight_pairing {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Φ : EquivariantFiltrationFamily (l • σ.X.coordinate_le_of_le E.i) 0), Φ.Num_100 E.i ∧
      T.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).galois_weight_kernel (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 0 ∧
      ∀ G, σ.equivariant_family_condition G → Φ.equivariant_expansion_condition (G.coordinate_le_of_le E.i) 0 := by
  obtain ⟨T, E, Φ, good, norm_kronecker_eq_mul⟩ := σ.exists_scale_step_data hl
  refine ⟨T, E, ?_⟩
  rw [← coordinate_map_smul_1]
  exact ⟨Φ, good, norm_kronecker_eq_mul, fun G ⟨_, _, is_unit_of_invertible_change, le⟩ => σ.scaled_filtration_base_change_bound hl is_unit_of_invertible_change le E.i Φ good⟩
theorem exists_galois_weight_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.adjoint_sub_eq_smul_imaginary_unit u = (σ.push E).B.norm_kronecker_eq_mul (galois_weight_type.const l).root_enumeration_certificate_at_scale_1 (galois_weight_type.const l).galois_weight_kernel 0 ∧
      (∀ g, T.src.a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) u = u) ∧ (σ.X.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 0 u ∧
      (∀ G, σ.equivariant_family_condition G → (G.coordinate_le_of_le E.i).local_height_condition_on_valuation_subring 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, indexed_coordinate_functional p 2 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, norm_kronecker_eq_mul, local_derivation_defect_le⟩ := σ.exists_dual_coordinate_expansion.push_constant_weight_pairing (l := l) (by rwa [FundamentalIntervalMeasure.dual_expansion_dimension])
  have f_eq : ∀ (G : EquivariantVectorCovectorFamily σ.S.src.a) i, (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i).f i = (G.coordinate_le_of_le E.transfer_twist.i).h i :=
    fun G i => congrArg E.i.adjoint_sub_eq_smul_imaginary_unit (G.derivation_lift_fst i)
  have h_eq : ∀ (G : EquivariantVectorCovectorFamily σ.S.src.a) i, (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i).h i = (G.coordinate_le_of_le E.transfer_twist.i).f i :=
    fun G i => congrArg E.i.adjoint_sub_eq_smul_imaginary_unit (G.associated_family_apply i)
  refine ⟨T.exists_residue_specialization (local_component_lifting p), E.transfer_twist, Φ.block_diagonal_adjoint, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine norm_kronecker_eq_mul.trans ((binary_sum_comm _ _).trans ?_)
    simp only [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame]
    exact congrArg₂ _ (congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit (associated_family_apply _ 0)) (congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit (derivation_lift_fst _ 0))
  · exact (congrArg (T.src.a.adjoint_sub_eq_smul_imaginary_unit · Φ.block_diagonal_adjoint) (reindex_local_component subsequence_embedding g)).trans (Φ.block_adjoint_fixed _)
  · have o := PrimeMeasureBounds_5.compatible_pair_at (σ.X.exists_dual_coordinate_expansion.coordinate_le_of_le E.i) 0
    have h := o.weighted_matrix_condition_add_2 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ (local_derivation_defect_le _ σ.equivariant_family_self.exists_dual_coordinate_expansion)).1
      (o.weighted_matrix_condition_smul_2 (o.weighted_matrix_condition_smul_2 o.weighted_matrix_self l) (((p : ℝ≥0) + 1) / 2))
    rw [local_height_condition_on_valuation_subring, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : theta_transformation_law (l • σ.X.exists_dual_coordinate_expansion.coordinate_le_of_le E.i) (G.exists_dual_coordinate_expansion.coordinate_le_of_le E.i) := by
      simpa only [EquivariantVectorCovectorFamily.one_smul_family] using ((transformation_law_reindex_iff E.i).2 hG.exists_dual_coordinate_expansion.local_sections_of_radial_contraction).smul l 1
    rw [local_height_condition_on_valuation_subring, ← f_eq, ← h_eq]
    exact (Φ.local_height_succ hc (local_derivation_defect_le _ hG.exists_dual_coordinate_expansion 2 le_rfl) 0).2.symm
  · have h := PrimeMeasureDistribution.bilinear_block_diagonal_nonneg Φ good (z := Mri_100.algebraic_independent_of_adjoin_eq_top A) ?_ fun v wed_100 h₂ => ?_
    · rwa [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, residual_independence_map] at h
    · rw [EquivariantVectorCovectorFamily.h, covector_eval_smul, matrix_family_bilinear_form_smul_right, reindex_height_apply, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, ← EquivariantVectorCovectorFamily.h, associated_family_apply,
        (PrimeMeasureDistribution.bilinear_form_filtration_bound σ.X hA (exponent_ne_zero_1 0) (by simp)).1, mul_zero]
    · rw [smul_family_apply, matrix_family_bilinear_form_smul_right, map_equivariant_family_apply, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, dual_expansion_apply, (PrimeMeasureDistribution.bilinear_form_filtration_bound σ.X hA wed_100 h₂).2,
        mul_zero]
theorem exists_residue_operator_lift {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (Q : GradedOperatorExpansion T.src.a),
      (∀ v ≠ 0, T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) = ((σ.push E).B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).F v) ∧
      (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
      (∀ G, σ.equivariant_family_condition G → Q.equivariant_expansion_condition (G.coordinate_le_of_le E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, indexed_coordinate_functional p 1 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := exists_subset_shift_of_norm_le subsequence_embedding σ.S
  obtain ⟨T₁, E₁, u, normalized_inverse_data_of_eval, fixed, kX, h_loc_3277, pos⟩ := (σ.push sh.E).exists_galois_weight_data (l := l) (by rwa [FundamentalIntervalMeasure.map_preserves_index])
  obtain ⟨T₂, E₂, Φ, good, block_diagonal_adjoint, local_derivation_defect_le⟩ := ((σ.push sh.E).push E₁).push_constant_weight_pairing (l := l)
    (by rwa [FundamentalIntervalMeasure.map_preserves_index, FundamentalIntervalMeasure.map_preserves_index])
  have link : PrimeMeasureDistribution.ScaledFiltrationCompatibility (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.adjoint_sub_eq_smul_imaginary_unit u) := by
    refine ⟨by rwa [FundamentalIntervalMeasure.map_preserves_index, FundamentalIntervalMeasure.map_preserves_index, FundamentalIntervalMeasure.map_preserves_index], block_diagonal_adjoint, ?_, fun g => ?_,
      (map_weighted_matrix_condition _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ normalized_inverse_data_of_eval).trans ((map_binary_sum _ _ _ _).trans ?_))
      simp only [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.frame_coordinate_commutes]
      rfl
    · exact (E₂.i.map_action_1 _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.exists_residue_operator_lift
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).exists_residue_specialization _)).trans E₃, Q, fun v wed_100 => ?_, star, fun G coordinate_mem_of_level_le => ?_,
    fun A hA => ?_⟩
  · rw [line v wed_100]
    simp only [FundamentalIntervalMeasure.frame_coordinate_commutes]
    exact congrArg (fun x => E₃.i'.adjoint_sub_eq_smul_imaginary_unit (E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit x))) ((sh.coordinate_specialization_equiv _).F wed_100).symm
  · have h_loc_5458 := (coordinate_mem_of_level_le.push sh.E).push E₁
    have h := hG _ (h_loc_5458.push E₂).local_sections_of_radial_contraction (local_derivation_defect_le _ h_loc_5458) ((map_weighted_matrix_condition _ _).2 (h_loc_3277 _ (coordinate_mem_of_level_le.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.adjoint_sub_eq_smul_imaginary_unit (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit x))
    have move (z) : Mri_100.weighted_witt_matrix_condition (j ((G.coordinate_le_of_le sh.E'.i).f 0)) (j ((G.coordinate_le_of_le sh.E'.i).h 0)) z =
        Mri_100.weighted_witt_matrix_condition (j (((G.coordinate_le_of_le sh.E.i).exists_residue_specialization subsequence_embedding).f 0)) (j (((G.coordinate_le_of_le sh.E.i).exists_residue_specialization subsequence_embedding).h 0)) z := by
      rw [(sh.map_sub_sum_zsmul G).1, (sh.map_sub_sum_zsmul G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.coo_107 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v wed_100 h₂ => PrimeMeasureDistribution.bilinear_form_filtration_bound (σ.X.coordinate_le_of_le sh.E.i) hA₀ (v := v) wed_100 h₂
    have hF : ∀ v ≠ 0, indexed_coordinate_functional p 2 v = 0 → matrix_family_bilinear_form (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit (Mri_100.algebraic_independent_of_adjoin_eq_top A₀)))
        ((l • ((σ.X.coordinate_le_of_le sh.E.i).coordinate_le_of_le E₁.i).coordinate_le_of_le E₂.i).F v) = 0 := fun v wed_100 h₂ => by
      rw [smul_family_apply, matrix_family_bilinear_form_smul_right, map_equivariant_family_apply, map_equivariant_family_apply]
      simp only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1]
      rw [(zero v wed_100 h₂).1, mul_zero]
    have hH : matrix_family_bilinear_form (E₂.i.adjoint_sub_eq_smul_imaginary_unit (E₁.i.adjoint_sub_eq_smul_imaginary_unit (Mri_100.algebraic_independent_of_adjoin_eq_top A₀))) ((l • ((σ.X.coordinate_le_of_le sh.E.i).coordinate_le_of_le E₁.i).coordinate_le_of_le E₂.i).h 0) = 0 := by
      rw [EquivariantVectorCovectorFamily.h, covector_eval_smul, matrix_family_bilinear_form_smul_right, reindex_height_apply, reindex_height_apply]
      simp only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1]
      rw [← basis_eq_coordinate_functional, (zero _ (exponent_ne_zero_1 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (exponent_ne_zero_1 0) (by simp)) hH (PrimeMeasureDistribution.bilinear_prime_power_nonneg Φ good hH hF zero_ne_one) (PrimeMeasureDistribution.bilinear_block_diagonal_nonneg Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((map_preserves_bilinear_form_1 _ _ _ _).trans (congrArg (matrix_family_bilinear_form · u) (residual_independence_map _ _ A₀))).symm)
    simp only [AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, residual_independence_map] at h
    exact h
theorem exists_compatible_theta_data {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) :
    ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T) (P : EquivariantVectorCovectorFamily T.src.a), (σ.push E).BaseChangeCompatibility P (galois_weight_type.const l).bounded_sum_nat_ceil ∧
      CompatibleThetaPair (l • σ.X.coordinate_le_of_le E.i) P ∧ ∀ G, σ.equivariant_family_condition G → theta_transformation_law (G.coordinate_le_of_le E.i) P := by
  set c : galois_weight_type (p := p) := (galois_weight_type.const l).bounded_sum_nat_ceil
  obtain ⟨T₁, E₁, R, h_arg_7397, -, h_arg_2225, -⟩ := σ.exists_dual_coordinate_expansion.exists_residue_operator_lift (l := l) (by rwa [FundamentalIntervalMeasure.dual_expansion_dimension])
  obtain ⟨T, E₂, Q, h_arg_987, star, h_arg_7539, pos⟩ := (σ.push E₁.transfer_twist).exists_residue_operator_lift (l := l) (by rwa [FundamentalIntervalMeasure.map_preserves_index])
  obtain ⟨Q', hQ'⟩ := PrimeMeasureDistribution.exists_transport_graded_expansion R E₂.i.transfer_twist
  set τ := σ.push (E₁.transfer_twist.trans E₂)
  have frame_vanishing_and_independence : τ.B.frame_vanishing_and_independence c = ((σ.B.frame_vanishing_and_independence c).coordinate_le_of_le E₁.transfer_twist.i').coordinate_le_of_le E₂.i' := (PrimeMeasureDistribution.push_over σ _).frame_vanishing_and_independence c
  have h_loc_1675 : T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F (e p 0)) = (τ.B.frame_vanishing_and_independence c).f 0 := by
    rw [h_arg_987 _ (exponent_ne_zero_1 0), frame_vanishing_and_independence]
    simp only [FundamentalIntervalMeasure.frame_coordinate_commutes]
    rfl
  have h_loc_8277 : ∀ i, T.d.adjoint_sub_eq_smul_imaginary_unit (Q'.F (e p i)) = (τ.B.frame_vanishing_and_independence c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (h_arg_7397 _ (exponent_ne_zero_1 i))).trans ?_))
    simp only [frame_vanishing_and_independence, FundamentalIntervalMeasure.frame_coordinate_commutes, FundamentalIntervalMeasure.dual_expansion_commutes_with_frame]
    exact congrArg (fun x => E₂.i'.adjoint_sub_eq_smul_imaginary_unit (E₁.i'.adjoint_sub_eq_smul_imaginary_unit x)) (derivation_lift_fst _ i)
  have h_le_3163 : ∀ G, σ.equivariant_family_condition G → ∀ i ≤ 1, (G.coordinate_le_of_le E₁.transfer_twist.i).local_height_condition_on_valuation_subring 0 (R.F (e p i)) := fun G hG i hi => by
    have h := h_arg_2225 _ hG.exists_dual_coordinate_expansion
    rw [GradedOperatorExpansion.equivariant_expansion_condition, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, f, EquivariantVectorCovectorFamily.h, map_equivariant_family_apply, reindex_height_apply, ← f, ← EquivariantVectorCovectorFamily.h, derivation_lift_fst, associated_family_apply] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have adj_100 : Mri_100.compatible_ring_filtrations (Q.F (e p 0)) (Q'.F (e p 0)) :=
    compatible_of_image T.d.toMeasurePreservingSubmoduleMap (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ Mri_100.compatible_ring_filtrations h_loc_1675 (h_loc_8277 0)).mpr (τ.B.frame_vanishing_and_independence c).adj_100)
  have ske_100 : matrix_family_bilinear_form (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((bilinear_form_le_map T.d.toMeasurePreservingSubmoduleMap _ _).trans_eq ?_) ?_
    · exact (congrArg₂ matrix_family_bilinear_form h_loc_1675 (h_loc_8277 1)).trans (τ.B.frame_vanishing_and_independence c).prime_measure_compatibility
    · rw [matrix_family_pairing_comm, hQ']
      exact PrimeMeasureDistribution.matrix_family_pairing_nonneg Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ wed_100 hψ h =>
        PrimeMeasureDistribution.weighted_condition_of_pairing_ne_zero _ (PrimeMeasureDistribution.graded_expansion_fixed_at_basis R) (h_le_3163 _ σ.equivariant_family_self 1 le_rfl) wed_100 hψ h t
  obtain ⟨P, hF, hH⟩ := exists_equivariant_extension Q Q' adj_100 ske_100
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [EquivariantVectorCovectorFamily.h, hH _ (coordinate_functional_condition i), coordinate_functional_eq_basis]
  have compat : ∀ G, σ.equivariant_family_condition G → theta_transformation_law (G.coordinate_le_of_le (E₁.transfer_twist.trans E₂).i) P := fun G hG => by
    refine (theta_law_of_equivariant_expansion (fun i => hF _) hh (h_arg_7539 _ (hG.push E₁.transfer_twist)) ?_).symm
    rw [GradedOperatorExpansion.equivariant_expansion_condition, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, derivation_lift_fst, associated_family_apply, hQ', hQ']
    exact ⟨((map_weighted_matrix_condition _ _).2 (h_le_3163 G hG 0 zero_le_one)).symm, ((map_weighted_matrix_condition _ _).2 (h_le_3163 G hG 1 le_rfl)).symm⟩
  have is_unit_of_invertible_change : τ.BaseChangeCompatibility P c := ⟨compat _ σ.equivariant_family_self, by rw [← h_loc_1675, f, hF], by rw [← h_loc_8277, hh]⟩
  refine ⟨T, E₁.transfer_twist.trans E₂, P, is_unit_of_invertible_change, PrimeMeasureDistribution.compatible_theta_pair_of_frame_independence (τ.base_change_compatibility_smul l) is_unit_of_invertible_change ?_ ?_ (τ.B.compatible_theta_pair_ceil T.tgt.one _), compat⟩
  · simpa only [EquivariantVectorCovectorFamily.one_smul_family] using is_unit_of_invertible_change.compat.smul l 1
  · refine equivariant_pair_of_square_le T.src.one ?_
    simpa only [exists_aeval_compatible_specialization, equivariant_pairing_2, f, hF, projective_family_weight_2] using star
omit [IsAlgClosed K] in
private theorem equivariant_family_condition.over {σ τ : LocalMatrixApproximation K p} {E : Ext σ.S τ.S} (o : PrimeMeasureDistribution.Over σ τ E) {G} (h : σ.equivariant_family_condition G) :
    τ.equivariant_family_condition (G.coordinate_le_of_le E.i) :=
  let ⟨γ, C, is_unit_of_invertible_change, le⟩ := h
  ⟨γ, C, o.is_unit_of_invertible_change is_unit_of_invertible_change, o.X ▸ coordinate_map_smul_1 E.i C σ.X ▸ le.coordinate_le_of_le E.i⟩
private theorem exists_approximation_tower (l : ℕ → ℝ≥0) (hl : ∀ n, measure_scale_condition p σ.B.m (l n)) :
    ∃ (s : ℕ → LocalMatrixApproximation K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, EquivariantVectorCovectorFamily (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, PrimeMeasureDistribution.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).BaseChangeCompatibility (P n) (galois_weight_type.const (l n)).bounded_sum_nat_ceil ∧
        CompatibleThetaPair (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).equivariant_family_condition G → theta_transformation_law (G.coordinate_le_of_le (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : LocalMatrixApproximation K p // τ.B.m = σ.B.m}) => τ.1.exists_compatible_theta_data (τ.2 ▸ hl n)
  let s : ℕ → {τ : LocalMatrixApproximation K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.map_preserves_index τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨PrimeMeasureDistribution.push_over _ _, hP n (s n)⟩⟩
private theorem exists_common_theta_extension (l : ℕ → ℝ≥0) (hl : ∀ n, measure_scale_condition p σ.B.m (l n)) :
    ∃ (Ω : LocalMatrixApproximation K p) (E : Ext σ.S Ω.S) (P : ℕ → EquivariantVectorCovectorFamily Ω.S.src.a), PrimeMeasureDistribution.Over σ Ω E ∧
      (∀ n, Ω.BaseChangeCompatibility (P n) (galois_weight_type.const (l n)).bounded_sum_nat_ceil ∧ CompatibleThetaPair (l n • Ω.X) (P n)) ∧ ∀ m n, theta_transformation_law (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.exists_approximation_tower l hl
  obtain ⟨Ω, L, lim, comm⟩ := PrimeMeasureDistribution.exists_equivariant_approximating_sequence s E fun n => (h n).1
  have coordinate_mem_of_level_le : ∀ m n, m + 1 ≤ n → ∃ G, (s n).equivariant_family_condition G ∧ G.coordinate_le_of_le (L n).i = (P m).coordinate_le_of_le (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        EquivariantVectorCovectorFamily.smul_smul_1 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have support_condition_1 : ∀ m n, m < n → theta_transformation_law ((P m).coordinate_le_of_le (L (m + 1)).i) ((P n).coordinate_le_of_le (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := coordinate_mem_of_level_le m n hn
    rw [← e, ← comm]
    exact (transformation_law_reindex_iff _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).coordinate_le_of_le (L (n + 1)).i, lim 0, fun n => ⟨(lim _).is_unit_of_invertible_change (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← coordinate_map_smul_1]
    exact (h n).2.2.1.bound_of_prescribed_local_factors (s (n + 1)).S.src.one (prescribed_local_factors _ _) (prescribed_local_factors _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [support_condition_1 m n hn, theta_transformation_refl _, (support_condition_1 n m hn).symm]
theorem exists_dense_equivariant_extension : ∃ (T : ScaleStepHypotheses K (residue_linear_subgroup p)) (E : Ext σ.S T), Nonempty (DenseEquivariantApproximation (σ.X.coordinate_le_of_le E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := PrimeMeasureDistribution.exists_dense_admissible_scales (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exists_common_theta_extension l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (PrimeMeasureDistribution.compatible_theta_pair_of_frame_independence (h _).1 (h _).1 (compat _ _) (h _).2.place_outside ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.rounded_constant_pair_bound Ω.S.tgt.one h₀ h₁ h₂
end LocalMatrixApproximation

end Ari_102.PrimeLocalAnalysis
