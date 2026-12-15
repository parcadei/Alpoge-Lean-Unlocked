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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
private theorem sum_norm_sq_le_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {σ u w : X}
    (hu : isi_100 u ^ 2 ≤ matrix_family_bilinear_form σ u) (hw : isi_100 w ^ 2 ≤ matrix_family_bilinear_form σ w) (h : matrix_family_bilinear_form u w ≤ 0) :
    isi_100 u ^ 2 + isi_100 w ^ 2 ≤ isi_100 σ ^ 2 := by
  nlinarith [pairing_box_add_of_opposite σ u w, norm_add_sq_1 u w, (le_abs_self _).trans (abs_bilinear_form_le_1 σ (u ⊞₂ w)),
    sq_nonneg (isi_100 σ - isi_100 (u ⊞₂ w)), matrix_norm_nonneg σ, matrix_norm_nonneg (u ⊞₂ w)]

open PrimeDensity_6 in
theorem exists_common_probability {h_loc_21430 O₁ : ProbabilityAction K (residue_linear_subgroup p)} (j : AdmissibleActionHom h_loc_21430.a O₁.a) (hc : CentralComplementPair h_loc_21430.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantVectorCovectorFamily h_loc_21430.a) (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : ProbabilityAction K (residue_linear_subgroup p)) (i : AdmissibleActionHom O₁.a O₂.a) (Φ : EquivariantFiltrationFamily (((𝒢 i₀).coordinate_le_of_le j).coordinate_le_of_le i) 0),
      (∀ k, Φ.equivariant_expansion_condition (((𝒢 k).coordinate_le_of_le j).coordinate_le_of_le i) 0) ∧
      isi_100 Φ.block_diagonal_adjoint ^ 2 ≤ (((𝒢 i₀).coordinate_le_of_le j).coordinate_le_of_le i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) O₁.exp_bound_of_based_comparison
  choose Φ Ψ hst h_ne_zero_1097 h_loc_11894 using fun n : ℕ =>
    exists_uniform_test_expansion h_loc_21430.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨local_condition_of_not_dvd, hu⟩, ⟨residue_approximation_of_discrete_norm, hs⟩, hk, -⟩ :=
    EquivariantFiltrationFamily.exists_ultralimit_functional E t0 fun n => (Φ n).map h_loc_21430.one j
  obtain ⟨h_loc_7724, ⟨valuation_bound_weighted_family, wed_100⟩, ⟨exists_ring_maps_with_nilpotent_images, hw⟩, -⟩ :=
    EquivariantFiltrationFamily.exists_ultralimit_functional (E.exists_residue_specialization (local_component_lifting p)) t0 fun n => (Ψ n).map h_loc_21430.one (j.exists_residue_specialization (local_component_lifting p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).expansion_condition_map h_loc_21430.one j (h_ne_zero_1097 n k), ?_⟩
  set g := residue_elementary_transform p 0 1
  have tg : ultrafilter_bounded (hyperfilter ℕ) fun n => O₁.a.adjoint_sub_eq_smul_imaginary_unit g ((Ψ n).map h_loc_21430.one (j.exists_residue_specialization (local_component_lifting p))).block_diagonal_adjoint :=
    ultrafilter_bounded.ultrafilter_family_condition_congr valuation_bound_weighted_family fun n => Fin_101.map_preserves_theta_level _ _ _
  have h_loc_2008 : T.src.a.adjoint_sub_eq_smul_imaginary_unit g h_loc_7724.block_diagonal_adjoint = E.U.lim _ := wed_100 ▸ E.ultraproduct_action_eq_componentwise_map g valuation_bound_weighted_family
  have pr : ∀ n, matrix_family_bilinear_form ((Φ n).map h_loc_21430.one j).block_diagonal_adjoint (O₁.a.adjoint_sub_eq_smul_imaginary_unit g ((Ψ n).map h_loc_21430.one (j.exists_residue_specialization (local_component_lifting p))).block_diagonal_adjoint) =
      matrix_family_bilinear_form (Φ n).block_diagonal_adjoint (h_loc_21430.a.adjoint_sub_eq_smul_imaginary_unit g (Ψ n).block_diagonal_adjoint) := fun n => by
    rw [EquivariantFiltrationFamily.map_block_diagonal_adjoint_1, EquivariantFiltrationFamily.map_block_diagonal_adjoint_1]
    exact (congrArg _ (j.map_action_1 g _).symm).trans (adjoint_preserves_pairing j _ _)
  have hip : matrix_family_bilinear_form Φ'.block_diagonal_adjoint (T.src.a.adjoint_sub_eq_smul_imaginary_unit g h_loc_7724.block_diagonal_adjoint) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ h_loc_2008 ▸ E.U.tendsto_bilinear_form_1 (fun _ => O₁.one) local_condition_of_not_dvd tg)
      (by have := t0.mul (E.U.tendsto_scaled_values_of_submodule_limit (fun _ => O₁.one) valuation_bound_weighted_family); rwa [zero_mul] at this) fun n => ?_
    rw [pr, EquivariantFiltrationFamily.map_block_diagonal_adjoint_1, integrality_test_transfer]
    exact (Φ n).block_adjoint_error_bound h_loc_21430.one hc (hst n) (Ψ n)
  have hlo_119 : isi_100 (T.src.a.adjoint_sub_eq_smul_imaginary_unit g h_loc_7724.block_diagonal_adjoint) ^ 2 ≤ matrix_family_bilinear_form Φ'.sig (T.src.a.adjoint_sub_eq_smul_imaginary_unit g h_loc_7724.block_diagonal_adjoint) := by
    rw [PrimeMeasureBounds_5.integral_test_invariant_1, ← h_loc_7724.adjoint_self_pairing_eq_norm_sq]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ wed_100 ▸ E.U.tendsto_bilinear_form_1 (fun _ => O₁.one) exists_ring_maps_with_nilpotent_images valuation_bound_weighted_family).sub t0; rwa [sub_zero] at this)
      (hs ▸ h_loc_2008 ▸ E.U.tendsto_bilinear_form_1 (fun _ => O₁.one) residue_approximation_of_discrete_norm tg) fun n => ?_
    simp only [EquivariantFiltrationFamily.map_sig, EquivariantFiltrationFamily.map_block_diagonal_adjoint_1]
    change matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit _) (j.adjoint_sub_eq_smul_imaginary_unit _) - _ ≤ matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit _) (O₁.a.adjoint_sub_eq_smul_imaginary_unit g (j.adjoint_sub_eq_smul_imaginary_unit _))
    rw [← j.map_action_1, adjoint_preserves_pairing, adjoint_preserves_pairing]
    exact h_loc_11894 n
  have key := sum_norm_sq_le_norm_sq (le_of_eq (Φ'.adjoint_self_pairing_eq_norm_sq).symm) hlo_119 hip
  have hΨ := h_loc_7724.half_square_le_norm_sq T.src.one
  simp only [Φ'.sigma_sq_eq T.src.one, PrimeMeasureBounds_5.integral_test_invariant_1, coordinate_shift_preserves_space O₁.one, coordinate_shift_preserves_space h_loc_21430.one,
    dual_expansion_preserves_base h_loc_21430.one] at hΨ key ⊢
  linarith

theorem exists_equivariant_family_extension (O : ProbabilityAction K (residue_linear_subgroup p)) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantVectorCovectorFamily O.a)
    (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (𝒢' : ι → EquivariantVectorCovectorFamily O'.a) (P : EquivariantVectorCovectorFamily O'.a),
      (∀ i, d.PrescribedLocalFactors (𝒢 i) (𝒢' i)) ∧ (∀ i, theta_transformation_law (𝒢' i) P) ∧ CompatibleThetaPair (𝒢' i₀) P := by
  obtain ⟨O₁, h_loc_21430, d, j, h_loc_21800, hc, hd⟩ := equivariant_family_transport O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := exists_common_probability j hc h_loc_21800
    (fun i k => (transformation_law_reindex_iff j).1 ((hd i).local_sections_of_radial_contraction (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := exists_subset_shift_of_norm_le subsequence_embedding O₂.exp_bound_of_based_comparison
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨h_arg_10360, c, b', hg, hb'⟩ := exists_invariant_compatible_subspace (T.src.exists_residue_specialization (exists_reindex_transcendence_basis p subsequence_embedding)) Φ₁.b Φ₁.subgroup_fixes_base
  obtain ⟨Q, hQ, nonproportional_of_distinct_unit_residues, hs, hdist, h_le_6249⟩ :=
    Φ₁.exists_residue_operator_lift T.src.one
      (by rw [hΦ₁, EquivariantFiltrationFamily.map_block_diagonal_adjoint_1, PrimeDensity_6.integrality_test_transfer, coordinate_shift_preserves_space O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, ultrafilter_prime_weight⟩ := GradedOperatorExpansion.exists_equivariant_expansion h_arg_10360 Q nonproportional_of_distinct_unit_residues
  have step : ∀ k, ∃ G : EquivariantVectorCovectorFamily O'.a,
      ((((d.trans i.siegel_value_le_of_polynomial_map).trans σ.E'.i.siegel_value_le_of_polynomial_map).trans c).trans d').PrescribedLocalFactors (𝒢 k) G ∧ theta_transformation_law G P ∧
      G.f 0 = d'.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit (((((h_loc_21800 k).coordinate_le_of_le j).coordinate_le_of_le i).coordinate_le_of_le σ.E.i).f 1)) ∧
      ((((h_loc_21800 k).coordinate_le_of_le j).coordinate_le_of_le i).coordinate_le_of_le σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := h_le_6249 _ (hΦ₁ ▸ Φ.expansion_condition_map O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := ultrafilter_prime_weight G' hQ'
    have curve_point_vanishing_of_fiber_hypotheses := ((((hd k).trans (prescribed_local_factors i _)).trans ((prescribed_local_factors σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.map_sub_sum_zsmul _))).trans hc').trans hd'
    exact ⟨G, curve_point_vanishing_of_fiber_hypotheses, hP', by rw [hd'.1, hc'.1, residue_mul_basis_eq_sum, subsequence_embedding_eq_succ],
      ((residue_specialization_preserves_base T.src.one _ subsequence_embedding).symm.le.trans (support_le_of_prescribed_local_factors T.src.one hc')).trans
        (support_le_of_prescribed_local_factors h_arg_10360.one hd')⟩
  choose 𝒢' h_loc_3012 hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, h_loc_3012, hcomp, distance_sq_estimate O'.one (hcomp i₀)
    (x := ((((h_loc_21800 i₀).coordinate_le_of_le j).coordinate_le_of_le i).coordinate_le_of_le σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (matrix_norm_nonneg _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have h_mem_1051 : ∀ s, P.F (projective_line_vector_1 s) = d'.adjoint_sub_eq_smul_imaginary_unit (Q.F (projective_line_vector_1 s)) := fun s => hP _ (basis_add_smul_ne_zero s)
    have hR := projective_weight_le_transformed h_arg_10360.one d'.toMeasurePreservingSubmoduleMap fun s => Q.F (projective_line_vector_1 s)
    change _ ≤ projective_family_weight_2 (fun s => P.F (projective_line_vector_1 s)) ^ 2
    rw [funext h_mem_1051, show P.f 0 = d'.adjoint_sub_eq_smul_imaginary_unit (Q.F (e p 0)) from hP _ (exponent_ne_zero_1 0), EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit,
      norm_map_1]
    exact hs.trans (pow_le_pow_left₀ (matrix_norm_nonneg _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.adjoint_sub_eq_smul_imaginary_unit (Q.F (e p 0)) from hP _ (exponent_ne_zero_1 0), EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit,
      EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, ← adjoint_map_nnreal_smul, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (adjoint_nonexpansive d'.toMeasurePreservingSubmoduleMap).dist_le_mul _ _) 2

end Ari_102.PrimeLocalAnalysis
