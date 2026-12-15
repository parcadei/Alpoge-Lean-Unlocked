module

public import P.IntegralLieMatrixRealization_M45919
public import P.BalancedIndicesEstimate_M89881
public import P.SumAuxiliaryDigitsEq_M79521
public import P.SublatticeInjectiveMatrixBound_M48806
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.RatioMultiplierMono_M87874
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.MatrixMulActionEqCompApply_M68111

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

theorem log_four_mul_le_twice_log_two_mul {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem log_pow_mono {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_four_mul_le_twice_log_two_mul hH) (Nat.cast_nonneg n)

theorem weighted_fibre_sum_difference : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U h_arg_1029 : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (h_arg_1029 v)) → (∀ v m, h_arg_1029 v m ≤ U v m) →
    (∀ v m, A.GeneratedSublattice (U v m)) → (∀ v m, A.GeneratedSublattice (h_arg_1029 v m)) →
      |subspace_weight node d b (assemble_coordinate_subspaces U) - subspace_weight node d b (assemble_coordinate_subspaces h_arg_1029)| ≤
        (Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029)) * (C * k * b * Real.log (2 * H)) +
          C * scaled_observable_preserves_invariant_tensors (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U h_arg_1029 hinj hH hn _hb hU hU'' hle hW h_loc_16231
  classical
  have h_loc_5380 : A.GeneratedSublattice (assemble_coordinate_subspaces U) := DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 fun v => DenseRationalPlaceSystem.generated_sublattice_product fun m => hW v m
  have h_loc_6624 : A.GeneratedSublattice (assemble_coordinate_subspaces h_arg_1029) := DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 fun v => DenseRationalPlaceSystem.generated_sublattice_product fun m => h_loc_16231 v m
  have h_loc_13353 : assemble_coordinate_subspaces h_arg_1029 ≤ assemble_coordinate_subspaces U := int_102.Sub.weighted_product_mono fun v => weighted_atlas_transform.submodule_family_sum_mono fun m => hle v m
  obtain ⟨h_loc_4065, h_loc_11000⟩ := pull_assembled_subspaces node hinj b hU
  obtain ⟨h_arg_11075, h_arg_10181⟩ := pull_assembled_subspaces node hinj b hU''
  have h_loc_12467 : A.GeneratedSublattice (pull node b (assemble_coordinate_subspaces U)) := DenseRationalPlaceSystem.generated_sublattice_comap _ h_loc_5380
  have h_loc_3499 : A.GeneratedSublattice (pull node b (assemble_coordinate_subspaces h_arg_1029)) := DenseRationalPlaceSystem.generated_sublattice_comap _ h_loc_6624
  have h_loc_23877 : pull node b (assemble_coordinate_subspaces h_arg_1029) ≤ pull node b (assemble_coordinate_subspaces U) := int_102.Sub.monotone_setoid_comap _ h_loc_13353
  have h_loc_86 : rational_matrix_height_bound (cast_int_matrix ℚ (Int_100 node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := abs_lie_matrix_entry_le_1 node hH hn b x y
    simp only [cast_int_matrix, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_loc_17465 : rational_matrix_height_bound (cast_int_matrix ℚ (WeightedColumnData node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := abs_weighted_column_entry_le node hH hn b x y
    simp only [cast_int_matrix, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_le_3244 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have h_le_4593 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have residue_comparison_reindex := com_125.sublattice_injective_matrix_bound d h_loc_5380 h_loc_6624 h_loc_13353 (Int_100 node b) (lie_matrix_mul_vec_injective node hinj b) h_le_3244 h_loc_86
  have h_loc_4629 := com_125.sublattice_injective_matrix_bound d h_loc_12467 h_loc_3499 h_loc_23877 (WeightedColumnData node b) (weighted_column_mul_vec_injective node hinj b) h_le_4593 h_loc_17465
  have h_loc_9411 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (Int_100 node b) (assemble_coordinate_subspaces U) = pull node b (assemble_coordinate_subspaces U) := h_loc_4065
  have h_loc_11330 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (Int_100 node b) (assemble_coordinate_subspaces h_arg_1029) = pull node b (assemble_coordinate_subspaces h_arg_1029) := h_arg_11075
  have h_loc_19458 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (WeightedColumnData node b) (pull node b (assemble_coordinate_subspaces U)) = assemble_coordinate_subspaces U := h_loc_11000
  have h_loc_15428 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (WeightedColumnData node b) (pull node b (assemble_coordinate_subspaces h_arg_1029)) = assemble_coordinate_subspaces h_arg_1029 := h_arg_10181
  rw [h_loc_9411, h_loc_11330] at residue_comparison_reindex
  rw [h_loc_19458, h_loc_15428] at h_loc_4629
  have h_loc_1562 : Fin_101.eta_100 (pull node b (assemble_coordinate_subspaces U)) = Fin_101.eta_100 (assemble_coordinate_subspaces U) := by
    rw [← FiniteMatrixWeights.auxiliary_space_measure_eq (weighted_column_mul_vec_injective node hinj b), h_loc_19458]
  have h_loc_24288 : Fin_101.eta_100 (pull node b (assemble_coordinate_subspaces h_arg_1029)) = Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029) := by
    rw [← FiniteMatrixWeights.auxiliary_space_measure_eq (weighted_column_mul_vec_injective node hinj b), h_loc_15428]
  rw [h_loc_1562, h_loc_24288] at h_loc_4629
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at residue_comparison_reindex h_loc_4629
  have hD : 0 ≤ Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029) := sub_nonneg.2 (Fin_101.ratio_multiplier_mono h_loc_13353)
  have hM : 0 ≤ scaled_observable_preserves_invariant_tensors (6 * k * b) := reciprocal_integral_bound_nonneg _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have residue_polynomial_1 := log_pow_mono hH (20 * k * b)
  have h_le_7708 := log_pow_mono hH (6 * k * b)
  have residue_matrix_finset_property : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have transform_root_certificate : (Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (residue_polynomial_1.trans_eq ?_) hD
    push_cast
    ring
  have derivation_pairing : (Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (Fin_101.eta_100 (assemble_coordinate_subspaces U) - Fin_101.eta_100 (assemble_coordinate_subspaces h_arg_1029)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (h_le_7708.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg residue_matrix_finset_property hL]
  unfold subspace_weight
  rw [abs_le]
  constructor <;> nlinarith

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
