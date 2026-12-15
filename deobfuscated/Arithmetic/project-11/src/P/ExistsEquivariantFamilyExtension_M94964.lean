module

public import P.ExistsUniformTestExpansion_M45001
public import P.ExistsResidueSpecialization_M45498
public import P.EquivariantFamilyTransport_M51680
public import P.ExistsEquivariantExpansion_M30878
public import P.MeasureConditionOfPerfectResidue_M97127
import P.MatrixActionSmul_M23618
import P.HomogeneousIdealVanishesSmul_M42680

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
private theorem sum_norm_sq_le_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {σ u w : X}
    (hu : isi_100 u ^ 2 ≤ matrix_family_bilinear_form σ u) (hw : isi_100 w ^ 2 ≤ matrix_family_bilinear_form σ w) (h : matrix_family_bilinear_form u w ≤ 0) : isi_100 u ^ 2 + isi_100 w ^ 2 ≤ isi_100 σ ^ 2 := by
  have h₁ := pairing_box_add_of_opposite σ u w
  have h₂ := (le_abs_self _).trans (abs_bilinear_form_le_1 σ (u ⊞₂ w))
  have h₃ := norm_add_sq_1 u w
  nlinarith [sq_nonneg (isi_100 σ - isi_100 (u ⊞₂ w))]
open PrimeDensity_6 in
theorem exists_common_probability {h_loc_21430 O₁ : ProbabilityAction K (residue_linear_subgroup p)} (j : AdmissibleActionHom h_loc_21430.a O₁.a) (hc : CentralComplementPair h_loc_21430.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → EquivariantVectorCovectorFamily h_loc_21430.a) (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : ProbabilityAction K (residue_linear_subgroup p)) (i : AdmissibleActionHom O₁.a O₂.a) (Φ : EquivariantFiltrationFamily (((𝒢 i₀).coordinate_le_of_le j).coordinate_le_of_le i) 0),
      (∀ k, Φ.equivariant_expansion_condition (((𝒢 k).coordinate_le_of_le j).coordinate_le_of_le i) 0) ∧
      isi_100 Φ.block_diagonal_adjoint ^ 2 ≤ (((𝒢 i₀).coordinate_le_of_le j).coordinate_le_of_le i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ der_100 local_derivation_defect_le cut using fun n => exists_uniform_test_expansion h_loc_21430.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => EquivariantFiltrationFamily.block_adjoint_error_bound h_loc_21430.one hc (Φ n) (der_100 n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) O₁.exp_bound_of_based_comparison
  have one : ∀ _ : ℕ, O₁.M.paired_integrals_eq_diagonal = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨sign_order_data_of_weights, hbl⟩, ⟨h_arg_10156, h_le_1139⟩, hK, -⟩ := EquivariantFiltrationFamily.exists_ultralimit_functional E hε fun n => (Φ n).map h_loc_21430.one j
  obtain ⟨h_loc_7724, ⟨h_arg_10468, hbq⟩, ⟨h_arg_5636, h_arg_14318⟩, -⟩ :=
    EquivariantFiltrationFamily.exists_ultralimit_functional (E.exists_residue_specialization (local_component_lifting p)) hε fun n => (Ψ n).map h_loc_21430.one (j.exists_residue_specialization (local_component_lifting p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).expansion_condition_map h_loc_21430.one j (local_derivation_defect_le n k), ?_⟩
  simp only [EquivariantFiltrationFamily.map_block_diagonal_adjoint_1, EquivariantFiltrationFamily.map_sig, AdmissibleActionHom.specialization_preserves_adjoint_difference] at sign_order_data_of_weights hbl h_arg_10156 h_le_1139 h_arg_10468 hbq h_arg_5636 h_arg_14318
  replace hbq : h_loc_7724.block_diagonal_adjoint = E.U.lim fun n => j.adjoint_sub_eq_smul_imaginary_unit (Ψ n).block_diagonal_adjoint := hbq
  replace h_arg_14318 : h_loc_7724.sig = E.U.lim fun n => j.adjoint_sub_eq_smul_imaginary_unit (Ψ n).sig := h_arg_14318
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) h_loc_7724.block_diagonal_adjoint := ⟨_, rfl⟩
  have h_loc_1233 : w = E.U.lim fun n => j.adjoint_sub_eq_smul_imaginary_unit (h_loc_21430.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (Ψ n).block_diagonal_adjoint) := by
    simp only [hw, hbq, E.ultraproduct_action_eq_componentwise_map _ h_arg_10468, j.map_action_1]
  have exists_ring_maps_with_nilpotent_images : ultrafilter_bounded (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.adjoint_sub_eq_smul_imaginary_unit (h_loc_21430.a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (Ψ n).block_diagonal_adjoint) :=
    h_arg_10468.ultrafilter_family_condition_congr fun n => by rw [j.map_action_1]; exact Fin_101.map_preserves_theta_level _ _ _
  have nhds_within_eq_of_generation_bounds : isi_100 w = isi_100 h_loc_7724.block_diagonal_adjoint := hw ▸ PrimeMeasureBounds_5.integral_test_invariant_1 _ _ _
  have ske_100 : matrix_family_bilinear_form Φ'.block_diagonal_adjoint w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_scaled_values_of_submodule_limit one h_arg_10468)
    rw [zero_mul] at lim
    rw [hbl, h_loc_1233]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_bilinear_form_1 one sign_order_data_of_weights exists_ring_maps_with_nilpotent_images) lim fun n => ?_
    simpa only [adjoint_preserves_pairing, integrality_test_transfer] using indep n
  have col : isi_100 w ^ 2 ≤ matrix_family_bilinear_form Φ'.sig w := by
    have lim := (E.U.tendsto_bilinear_form_1 one h_arg_5636 h_arg_10468).sub hε
    have lim' := E.U.tendsto_bilinear_form_1 one h_arg_10156 exists_ring_maps_with_nilpotent_images
    rw [sub_zero, ← h_arg_14318, ← hbq, h_loc_7724.adjoint_self_pairing_eq_norm_sq, ← nhds_within_eq_of_generation_bounds] at lim
    rw [← h_le_1139, ← h_loc_1233] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [adjoint_preserves_pairing] using cut n
  have sum := sum_norm_sq_le_norm_sq Φ'.adjoint_self_pairing_eq_norm_sq.ge col ske_100
  have low := h_loc_7724.half_square_le_norm_sq T.src.one
  rw [coordinate_shift_preserves_space O₁.one, coordinate_shift_preserves_space h_loc_21430.one, dual_expansion_preserves_base h_loc_21430.one] at low
  rw [Φ'.sigma_sq_eq T.src.one, nhds_within_eq_of_generation_bounds] at sum
  rw [coordinate_shift_preserves_space O₁.one, coordinate_shift_preserves_space h_loc_21430.one] at sum ⊢
  linarith
theorem exists_equivariant_family_extension (O : ProbabilityAction K (residue_linear_subgroup p)) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantVectorCovectorFamily O.a) (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (𝒢' : ι → EquivariantVectorCovectorFamily O'.a) (P : EquivariantVectorCovectorFamily O'.a),
      (∀ i, d.PrescribedLocalFactors (𝒢 i) (𝒢' i)) ∧ (∀ i, theta_transformation_law (𝒢' i) P) ∧ CompatibleThetaPair (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := exists_subset_shift_of_norm_le subsequence_embedding O.exp_bound_of_based_comparison
  obtain ⟨O₁, h_loc_21430, d₁, j, h_loc_21800, hc, h₁⟩ := equivariant_family_transport T.src (fun i => (𝒢 i).coordinate_le_of_le σ.E.i)
    fun i k => (transformation_law_reindex_iff _).2 (h i k)
  have h₀ : ∀ i k, theta_transformation_law (h_loc_21800 i) (h_loc_21800 k) := fun i k =>
    (transformation_law_reindex_iff j).1 ((h₁ i).local_sections_of_radial_contraction (h₁ k) ((transformation_law_reindex_iff _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := exists_common_probability j hc h_loc_21800 h₀ i₀
  obtain ⟨h_arg_10360, c, b', hgr, hb'⟩ := exists_invariant_compatible_subspace (O₂.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) Φ.b Φ.subgroup_fixes_base
  obtain ⟨Q, -, h_le_8549, h_loc_6437, hdist, hG⟩ := Φ.exists_residue_operator_lift O₂.one hb c hgr hb'
  obtain ⟨h_arg_14491, h_le_4040, P, hP, hG'⟩ := Q.exists_equivariant_expansion h_arg_10360 h_le_8549
  choose G₃ h_loc_14710 hQ using fun k => hG _ (hK k)
  choose h_arg_13656 h_arg_4258 hcomp using fun k => hG' _ (hQ k)
  have operator_relations_of_anticommutation : ∀ k, (σ.E'.i.siegel_value_le_of_polynomial_map.trans ((d₁.exists_residue_specialization _).trans ((i₂.siegel_value_le_of_polynomial_map.exists_residue_specialization _).trans (c.trans h_le_4040)))).PrescribedLocalFactors
      (𝒢 k) (h_arg_13656 k) := fun k =>
    ((prescribed_local_factors σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.map_sub_sum_zsmul (𝒢 k))).trans
      (((h₁ k).exists_residue_specialization subsequence_embedding).trans (((prescribed_local_factors i₂ _).exists_residue_specialization subsequence_embedding).trans ((h_loc_14710 k).trans (h_arg_4258 k))))
  refine ⟨h_arg_14491, _, h_arg_13656, P, operator_relations_of_anticommutation, hcomp, distance_sq_estimate h_arg_14491.one (hcomp i₀)
    (x := (((h_loc_21800 i₀).coordinate_le_of_le j).coordinate_le_of_le i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := support_le_of_prescribed_local_factors (O₂.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)).one ((h_loc_14710 i₀).trans (h_arg_4258 i₀))
    rw [residue_specialization_preserves_base O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := projective_weight_le_transformed h_arg_10360.one h_le_4040.toMeasurePreservingSubmoduleMap fun s => Q.F (projective_line_vector_1 s)
    have h₃ : P.exists_aeval_compatible_specialization = projective_family_weight_2 (fun s => h_le_4040.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Q.F (projective_line_vector_1 s))) ^ 2 := by
      simp only [exists_aeval_compatible_specialization, equivariant_pairing_2, projective_family_weight_2, fun s => hP _ (basis_add_smul_ne_zero s)]; rfl
    have h₄ : isi_100 (P.f 0) = isi_100 (Q.F (e p 0)) := by
      rw [f, hP _ (exponent_ne_zero_1 0)]; exact norm_map_1 _ _
    rw [h₃, h₄]
    exact h_loc_6437.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (exponent_ne_zero_1 0), (h_arg_4258 i₀).1, (h_loc_14710 i₀).1, residue_mul_basis_eq_sum]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (adjoint_nonexpansive h_le_4040.toMeasurePreservingSubmoduleMap).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.adjoint_sub_eq_smul_imaginary_unit ((((h_loc_21800 i₀).coordinate_le_of_le j).coordinate_le_of_le i₂).f 1))
    rw [adjoint_map_nnreal_smul] at h₂
    simpa [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit] using h₂

end Ari_102.PrimeLocalAnalysis
