module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.LowCoordinateEstimate_M33499
public import P.PairingResidueWeights_M05742
public import P.TripotentDecompositionSum_M82829

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem sign_order_add_reverse (γ : ℝ → ℝ≥0) : sign_order_data r 1 γ + sign_order_data r 1 γ ∘ Fin.rev = bounded_evaluation_span r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [sign_order_data, bounded_evaluation_span, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem open_set_ratio_comparison (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) :
    Mri_100.compatible_ring_filtrations (field_range_le_of_ratios_generate S U lam ι r u) (field_range_le_of_ratios_generate S U lam ι r v) := by
  have pri_108 : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) :=
    (S.low_degree_compatible_and_mem_polar h_loc_2816 0 (r + 1)).1
  have pow_mul_unit_identity := low_coordinate_estimate S (r := r) (ι := ι) hW hUo hUI h_loc_2816 u
  have finite_intersection_property := low_coordinate_estimate S (r := r) (ι := ι) hW hUo hUI h_loc_2816 v
  have hsum : optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v ⊞₂ optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) u =
      (r : ℝ≥0) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_matrix_of_distinct_fibers S (sign_order_of_open hW hUo hUI) (sign_order_of_open hW hUo hUI)
      prime_sign_of_recursive_bound.1 prime_sign_of_recursive_bound.1 factorial_bound_uniformization huv
    rw [e, sign_order_add_reverse]
    exact PrimeMeasureSupport.bounded_evaluation_mem_homogeneous_span S hW hUo hUI h_loc_2816 hC
  unfold Mri_100.compatible_ring_filtrations field_range_le_of_ratios_generate
  set N := S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) with hN
  set Z := S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) with int_109
  set A := optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) u with hA
  set B := optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : Mri_100.compatible_ring_filtrations (t • N) (t • Z) := pri_108.symm.smul t
  have h_loc_6211 : Mri_100.weighted_witt_matrix_condition (t • N) (t • Z) A := Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 pri_108.symm pow_mul_unit_identity t
  have h_loc_11570 : Mri_100.weighted_witt_matrix_condition (t • N) (t • Z) B := Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 pri_108.symm finite_intersection_property t
  have h_loc_18960 : Mri_100.weighted_witt_matrix_condition (t • N) (t • Z) (t • N) := Mri_100.compatible_ring_filtrations.weighted_matrix_condition_self h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (Mri_100.compatible_ring_filtrations.independent_sum_assoc h' (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_add_2 h' h_loc_6211 h_loc_18960) h_loc_11570).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [MetricCone.binary_sum_comm (A ⊞₂ t • N) B, ← Mri_100.compatible_ring_filtrations.independent_sum_assoc h' h_loc_11570 h_loc_6211]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := Mri_100.compatible_ring_filtrations.independent_sum_assoc h' (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_add_2 h' h_loc_11570 h_loc_6211) h_loc_18960
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, MetricCone.smul_add_smul_same, ht, add_halves]
    _ = 0 := by
        rw [← MetricCone.smul_metric_cone_box, show Z ⊞₂ N = 0 from pri_108, MetricCone.smul_zero_1]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
