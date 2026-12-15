module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.LowCoordinateEstimate_M33499
public import P.PairingResidueWeights_M05742
public import P.ConeOfNonnegativeFamily_M90789
public import P.UniformizationRowSum_M01645
public import P.WeightLeOfValuationLe_M06871
public import P.MeasurableBoundedOfFamilyBound_M36513
public import P.FamilyBoundSmul_M19925
public import P.LieEquationsUniformization_M95453
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
public import P.FinsetSumCharacterCongr_M50030
public import P.ReduceLieEquation_M12329
public import P.DistTranslateScaledSum_M19375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem factorial_weight_zero (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) :
    theta_signed_value S 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) 0 = (r : ℝ≥0) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  have hst : com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have h_mem_1980 : bounded_evaluation_span r 1 (recursive_weight_bound U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext i k μ
    simp only [bounded_evaluation_span, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : sign_order_condition_1 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) := by
    rw [h_mem_1980]
    intro i
    exact com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ hst
  have hcg : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
    simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed (p := p) hUI (1 : ℝ≥0)
  have e1 : theta_signed_value S 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) 0 = com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) :=
    residue_weight_eq_of_constant_order S hT (fun _ => rfl) factorial_bound_uniformization (some 0)
  rw [e1, h_mem_1980, com_125.Cone.weighted_span_nnreal_smul S (fun _ => hst) _ factorial_bound_uniformization]
  congr 1
  rw [PrimeMass_5.lower_space_eq_shifted_diagonal, S.eval_rational_shift h_loc_2816.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt Ari_102.Pri_101.DerivationEmbeddingInvariance.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport
  refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun l => ?_)
  rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  exact (com_125.Cone.projection_filtration_eq S (com_125.PrimeProfilePairing.measurable_recursive_weight_bound hUo.measurableSet)
    ⟨p, com_125.Cone.PrimeMeasures_2.weight_le_of_valuation_le hW hUI⟩ le_rfl
    (PrimeMass_5.lie_equations_uniformization (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0))) hcg)

theorem residue_weight_pair_of_open_set (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v ⊞₂ theta_signed_value S 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) = field_range_le_of_ratios_generate S U lam ι r v := by
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) :=
    (S.low_degree_compatible_and_mem_polar h_loc_2816 0 (r + 1)).1
  have h_mem_2162 := PrimeIndexedMeasures.elimination_data_of_compatible_pair h_loc_8599.symm (low_coordinate_estimate S hW hUo hUI h_loc_2816 (r := r) (ι := ι) v)
  rw [factorial_weight_zero S hW hUo hUI h_loc_2816]
  unfold field_range_le_of_ratios_generate
  set Z := S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) with int_109
  set N := S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) with hN
  set A := optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with h_arg_12545
  have h_loc_20193 : Z ⊞₂ N = 0 := h_loc_8599
  have h_loc_11407 : N ⊞₂ Z = 0 := h_loc_8599.symm
  have h_loc_22801 : HomogeneousEliminationData N Z Z := (elimination_data_of_sum_eq_zero h_loc_20193).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 h_loc_11407 c) (h_mem_2162.bilinear_rat_smul_left c) ((h_loc_22801.smul _).bilinear_rat_smul_left c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [h_arg_12545]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (HomogeneousEliminationData.opposite_translations_cancel h_loc_11407 (vanishes_iff_of_homogeneous_elimination N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [zero_box_add_1] at h
    rw [hc] at h
    rw [binary_sum_comm]
    exact h
  rw [e1, e2]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
