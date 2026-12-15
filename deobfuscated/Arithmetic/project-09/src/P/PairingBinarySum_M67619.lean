module

public import P.NormKroneckerEqMul_M05776
public import P.NumberFieldCoordinateConditions_M09897

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
open MetricCone Had_100 EquivariantVectorCovectorFamily PrimeMeasureBounds_5

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Y G W Y₁ Y₂ : EquivariantVectorCovectorFamily a} {Φ : EquivariantFiltrationFamily Y 0}

theorem exists_matching_filtration_family {ε : ℝ} (h : Y₁ = Y₂) (Φ : EquivariantFiltrationFamily Y₁ ε) : ∃ Ψ : EquivariantFiltrationFamily Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.block_diagonal_adjoint = Φ.block_diagonal_adjoint := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem weighted_matrix_of_algebraic_coordinates {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hn : Y.local_height_condition_on_valuation_subring 0 n) (hn' : Y.local_height_condition_on_valuation_subring 0 n')
    (hs : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (Y.F (projective_line_vector_1 s))) (h₁ : Φ.AlgebraicCoordinateData 0 n) (h₂ : Φ.AlgebraicCoordinateData 0 n') : Mri_100.weighted_witt_matrix_condition n n' Φ.H₀ := by
  have sum : ∑ s, matrix_family_bilinear_form (Y.F (projective_line_vector_1 s)) n + ∑ s, matrix_family_bilinear_form (Y.F (projective_line_vector_1 s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.exists_bounded_integral_realization (hs s)
  exact h.weighted_condition_of_is_compl (by linarith [h₁ hn, h₂ hn'])
theorem local_height_of_coordinate_data (hc : theta_transformation_law G Y) (h₁ : Φ.AlgebraicCoordinateData 0 (G.f 2)) (h₂ : Φ.AlgebraicCoordinateData 0 (G.h 2)) : G.local_height_condition_on_valuation_subring 2 Φ.H₀ :=
  weighted_matrix_of_algebraic_coordinates (compatible_pair_at G 2) (local_height_of_transformation_law hc 0 2) (local_height_of_theta_transformation hc 0 2)
    (fun s => hc.symm.weighted_condition_of_kernel_or_span (coordinate_functional_condition 2) (by simp) (basis_add_smul_ne_zero s) (.inl (by
      induction s using OnePoint.rec <;> simp [projective_line_vector_1]))) h₁ h₂
theorem pairing_binary_sum (hc : theta_transformation_law G Y) (h₁ : Φ.AlgebraicCoordinateData 0 G.V) (h₂ : Φ.AlgebraicCoordinateData 0 G.V') : Mri_100.weighted_witt_matrix_condition G.V G.V' Φ.H₀ :=
  weighted_matrix_of_algebraic_coordinates G.compatible_vector_covector_pair ((compatible_pair_at Y 0).weighted_matrix_condition_add_2 (local_height_of_transformation_law hc 0 0) (local_height_of_transformation_law hc 0 1))
    ((compatible_pair_at Y 0).weighted_matrix_condition_add_2 (local_height_of_theta_transformation hc 0 0) (local_height_of_theta_transformation hc 0 1)) (fun s => (hc.symm.weighted_conditions_of_theta_law s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_height_successor {z : M.F} (h₀ : G.local_height_condition_on_valuation_subring 0 z) (hV : Mri_100.weighted_witt_matrix_condition G.V G.V' z) : G.local_height_condition_on_valuation_subring 1 z := by
  have o := compatible_pair_at G 0
  have h₁ := o.pairing_box_add_of_opposite (local_height_of_transformation_law G.theta_transformation_refl 0 1) h₀
  have h₂ := o.symm.pairing_box_add_of_opposite (local_height_of_theta_transformation G.theta_transformation_refl 0 1).symm h₀.symm
  have h₃ : matrix_family_bilinear_form z G.V + matrix_family_bilinear_form z G.V' = 0 := G.compatible_vector_covector_pair.exists_bounded_integral_realization hV
  rw [V, V', binary_sum_comm, binary_sum_comm (G.h 0), h₁, h₂] at h₃
  exact (compatible_pair_at G 1).weighted_condition_of_is_compl (by linarith [o.bilinear_form_eq_neg h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_defect_nonpos {i : ℕ} {z : M.F} (h : G.local_height_condition_on_valuation_subring i z) : local_derivation_defect (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((compatible_pair_at G i).exists_bounded_integral_realization h)).le

theorem relation_term_retraction_composition [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (h₁ : ScalarRetractionFamily Y W Y₁) (h₂ : ScalarRetractionFamily W Y₂ Y)
    (v₁ : Φ.RelationTerm 0 Y₁) (v₂ : Φ.RelationTerm 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * local_derivation_defect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * isi_100 (W.f 0)) ^ 2 := by
  have o := compatible_pair_at Y 0
  have bounded_projection_weight := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.evaluation_of_pole_order_neg_one.1, binary_sum_comm (Y.f 0), o.double_translate_eq_self (local_height_of_theta_transformation bounded_projection_weight 0 0)]
  have w₁ := v₁ (local_height_of_transformation_law (h₁.local_sections_of_radial_contraction Y.theta_transformation_refl bounded_projection_weight) 0 0)
  have w₂ := v₂ (local_height_of_transformation_law (h₂.theta_law_of_scalar_retraction_1 bounded_projection_weight Y.theta_transformation_refl) 0 0)
  have n₁ : isi_100 (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ norm_add_sq_1 (Y.f 0) (W.f 0)
  have n₂ : isi_100 (Y₂.f 0) ^ 2 = _ := h₂.evaluation_of_pole_order_neg_one.1 ▸ norm_add_sq_1 (Y.f 0) (W.h 0)
  rw [(compatible_pair_at W 0).bilinear_form_eq_neg (local_height_of_transformation_law h₁.1 0 0), (compatible_pair_at W 0).witt_matrix_residue_comparison] at n₂
  rw [← h₁.evaluation_of_pole_order_neg_one.1, derivation_lift_identity hM, derivation_lift_identity hM, n₁] at w₁
  rw [e₂, derivation_lift_identity hM, derivation_lift_identity hM, n₂, (compatible_pair_at W 0).witt_matrix_residue_comparison] at w₂
  rw [local_derivation_defect]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * isi_100 (W.f 0))]

theorem nonpos_of_quadratic_error {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
