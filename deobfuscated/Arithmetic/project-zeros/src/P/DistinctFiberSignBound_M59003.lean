module
public import P.OpenSetRatioComparison_M31794
public import P.WeightedIntegerAdmissible_M83050

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem distinct_fiber_sign_bound (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) {a : SignOrderData r}
    (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : marked_geometric_fiber) :
    Mri_100.weighted_witt_matrix_condition (field_range_le_of_ratios_generate S U lam ι r u) (field_range_le_of_ratios_generate S U lam ι r v) (optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w) := by
  have pri_108 := open_set_ratio_comparison S (ι := ι) (r := r) hW hUo hUI h_loc_2816 huv
  rw [pri_108.filtration_split_iff]
  have h1 := PrimeLinearIndependence.optional_residue_pairing_nonneg S (ι := ι) hW hUo hUI h_loc_2816 ha haU w u
  have h2 := PrimeLinearIndependence.optional_residue_pairing_nonneg S (ι := ι) hW hUo hUI h_loc_2816 ha haU w v
  have h3 := pri_108.bilinear_le_adjoint_transform (optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w)
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
