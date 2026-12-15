module

public import P.ResidueDerivationData_M44821
public import P.UniformizationWeightedBound_M15822
public import P.ExtendAlgebraicallyIndependentCoordina_M74942

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

theorem drop (U : ResidueDerivationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      projective_point_field_condition h.toExt ρ w → quadruple_pair_condition h.toExt {u} {z, w} →
        |U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • w))| ≤ A * γ := by
  intro y u h_loc_99 z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, blo_104, hzJ, h_le_8654, hu₁, hz₁, hw₁, hnz, h_loc_16518, hdu, h_loc_6260, heq⟩ :=
    MetricWeights.extend_algebraically_independent_coordinates U h_loc_99 hz hw hap
  obtain ⟨z₂, h_loc_21826, h_arg_12929, h_arg_4798, h_lt_573⟩ := exists_supported_approximation h.toExt hz₁ hzJ U.theta_pos_3
  obtain ⟨w₂, h_arg_13159, h_arg_4552, h_arg_10230, h_loc_24226⟩ := exists_supported_approximation h.toExt hw₁ h_le_8654 U.theta_pos_3
  have hρ : 0 ≤ ρ := (MetricCone.matrix_norm_nonneg _).trans hnz
  have hθ : 0 ≤ U.θ := U.theta_pos_3.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.le_auxiliary_bound
  have h_loc_241 := U.generated_subring_le
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have h_le_7504 : isi_100 z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_lt_573
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have h_le_1903 : isi_100 w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at h_loc_24226
    change dist w₁ 0 ≤ ρ at h_loc_16518
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have h_mem_2037 : z₂ ∈ local_field_ball h.toExt U.r' := ⟨h_loc_21826, h_arg_12929, by linarith, J, blo_104, h_arg_4798⟩
  have h_mem_1575 : A • w₂ ∈ local_field_ball h.toExt U.r' := by
    obtain ⟨a, ha⟩ := h_arg_4552
    refine ⟨MetricApproximationData.admissible_field_set_smul h_arg_13159 A, ⟨A * a, ha.smul A⟩, ?_, J, blo_104, MetricWeights.supported_smul_and_projection_eq_zero A h_arg_10230⟩
    rw [MetricCone.gauss_valuation_smul]
    exact (mul_le_mul_of_nonneg_left h_le_1903 A.2).trans h_loc_241
  have h_mem_1062 : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) := by
    obtain ⟨h_exists_169, -⟩ := U.presentation_polynomials
    have h0 : admissible_field_set (A • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) := (h_exists_169 _ (U.mem i).2.1).1
    unfold admissible_field_set at h0 ⊢
    rw [Mri_100.residue_weight_eq_succ] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := MetricWeights.metric_approximation_of_filtration_bound (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) U.s.combined_coordinates_mem_range U.der_100 U.presentation_polynomials U.adm
    (U.mem i).2.1 h_mem_1062 hu₁ hz₁ hw₁ h_mem_2037 h_arg_13159 h_mem_1575 hdu h_lt_573 h_loc_24226 h_loc_6260 hnz h_loc_16518 U.linear_count_le_log_cube U.parameter_nonneg_4
  rw [heq]
  have ring_hom_ext_of_surjective_mod : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
