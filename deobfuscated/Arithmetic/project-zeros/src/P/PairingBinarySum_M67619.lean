module

public import P.NormKroneckerEqMul_M05776
public import P.NumberFieldCoordinateConditions_M09897

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
open MetricCone Had_100 EquivariantVectorCovectorFamily PrimeMeasureBounds_5

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Y G W Y₁ Y₂ : EquivariantVectorCovectorFamily a} {Φ : EquivariantFiltrationFamily Y 0}
theorem exists_matching_filtration_family {ε : ℝ} (h : Y₁ = Y₂) (Φ : EquivariantFiltrationFamily Y₁ ε) :
    ∃ Ψ : EquivariantFiltrationFamily Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.block_diagonal_adjoint = Φ.block_diagonal_adjoint := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem weighted_matrix_of_algebraic_coordinates {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hn : Y.local_height_condition_on_valuation_subring 0 n) (hn' : Y.local_height_condition_on_valuation_subring 0 n')
    (hs : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (Y.F (projective_line_vector_1 s))) (h₁ : Φ.AlgebraicCoordinateData 0 n) (h₂ : Φ.AlgebraicCoordinateData 0 n') :
    Mri_100.weighted_witt_matrix_condition n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.filtration_split_iff _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.weighted_condition_of_is_compl (by linarith [h₁ hn, h₂ hn'])
theorem local_height_of_coordinate_data (hc : theta_transformation_law G Y) (h₁ : Φ.AlgebraicCoordinateData 0 (G.f 2)) (h₂ : Φ.AlgebraicCoordinateData 0 (G.h 2)) :
    G.local_height_condition_on_valuation_subring 2 Φ.H₀ :=
  weighted_matrix_of_algebraic_coordinates (compatible_pair_at G 2) (local_height_of_transformation_law hc 0 2) (local_height_of_theta_transformation hc 0 2)
    (fun s => hc.symm.weighted_condition_of_kernel_or_span (coordinate_functional_condition 2) (by simp) (basis_add_smul_ne_zero s)
      (.inl (by cases s <;> simp [projective_line_vector_1]))) h₁ h₂
theorem pairing_binary_sum (hc : theta_transformation_law G Y) (h₁ : Φ.AlgebraicCoordinateData 0 G.V) (h₂ : Φ.AlgebraicCoordinateData 0 G.V') :
    Mri_100.weighted_witt_matrix_condition G.V G.V' Φ.H₀ :=
  weighted_matrix_of_algebraic_coordinates G.compatible_vector_covector_pair ((compatible_pair_at Y 0).weighted_matrix_condition_add_2 (local_height_of_transformation_law hc 0 0) (local_height_of_transformation_law hc 0 1))
    ((compatible_pair_at Y 0).weighted_matrix_condition_add_2 (local_height_of_theta_transformation hc 0 0) (local_height_of_theta_transformation hc 0 1))
    (fun s => (hc.symm.weighted_conditions_of_theta_law s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_height_successor {z : M.F} (h₀ : G.local_height_condition_on_valuation_subring 0 z) (hV : Mri_100.weighted_witt_matrix_condition G.V G.V' z) :
    G.local_height_condition_on_valuation_subring 1 z := by
  have o := compatible_pair_at G 0
  have k := G.theta_transformation_refl
  have := (G.compatible_vector_covector_pair.filtration_split_iff z).1 hV
  rw [V, V', binary_sum_comm (G.f 0), binary_sum_comm (G.h 0), o.pairing_box_add_of_opposite k.2.2.1 h₀,
    o.symm.pairing_box_add_of_opposite k.2.2.2.symm h₀.symm] at this
  exact ((compatible_pair_at G 1).filtration_split_iff z).2 (by linarith [(o.filtration_split_iff z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem local_defect_nonpos {i : ℕ} {z : M.F} (h : G.local_height_condition_on_valuation_subring i z) :
    local_derivation_defect (G.f i) (G.h i) z ≤ 0 := by
  rw [local_derivation_defect, ((compatible_pair_at G i).filtration_split_iff z).1 h, neg_zero]
theorem relation_term_retraction_composition [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (h₁ : ScalarRetractionFamily Y W Y₁)
    (h₂ : ScalarRetractionFamily W Y₂ Y) (v₁ : Φ.RelationTerm 0 Y₁) (v₂ : Φ.RelationTerm 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * local_derivation_defect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * isi_100 (W.f 0)) ^ 2 := by
  have o := compatible_pair_at Y 0
  have kf := local_height_of_transformation_law h₁.1.symm 0 0
  have linear_approximation_filter := local_height_of_theta_transformation h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.weighted_matrix_condition_add_2 o.weighted_matrix_condition_self kf)
  have a₂ := v₂ (by rw [h₂.evaluation_of_pole_order_neg_one.1]; exact o.weighted_matrix_condition_add_2 o.weighted_matrix_condition_self linear_approximation_filter)
  rw [h₁.2.1, binary_sum_comm (Y.f 0), o.double_translate_eq_self kf] at a₁
  rw [h₂.evaluation_of_pole_order_neg_one.1, binary_sum_comm (Y.f 0), o.double_translate_eq_self linear_approximation_filter, (compatible_pair_at W 0).witt_matrix_residue_comparison] at a₂
  have n₁ := h₁.2.1 ▸ norm_add_sq_1 (Y.f 0) (W.f 0)
  have n₂ := h₂.evaluation_of_pole_order_neg_one.1 ▸ norm_add_sq_1 (Y.f 0) (W.h 0)
  rw [(compatible_pair_at W 0).bilinear_form_eq_neg (local_height_of_transformation_law h₁.1 0 0), (compatible_pair_at W 0).witt_matrix_residue_comparison] at n₂
  simp only [derivation_lift_identity hM, zero_mul, add_zero] at a₁ a₂
  rw [local_derivation_defect, matrix_family_pairing_comm Φ.H₀, matrix_family_pairing_comm Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * isi_100 (W.f 0))]
theorem nonpos_of_quadratic_error {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
