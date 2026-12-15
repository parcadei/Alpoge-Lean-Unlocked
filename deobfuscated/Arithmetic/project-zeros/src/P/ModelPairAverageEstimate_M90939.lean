module

public import P.PowMulModByMonic_M83759
public import P.ValueDirectSumGeLogCard_M55779
public import P.LocalDegreeQuadraticEstimate_M13931
public import P.EvalSumElimEqAlgebraMapMul_M44466
public import P.CastIntSelectionMatrix_M30651

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem model_pair_average_estimate (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) {t : ℕ} (ht : t < 2 * F.local_pair_relation / b) :
    (value_direct_sum_ge_log_card (A.pl ℓ).T ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map F.lie_coordinate_transform) (fun s => block_coefficient_matrix_1 F b (s * b)) t).map
        (block_coefficient_matrix_1 F b (t * b)) ≤
      F.prime_polynomial_subspace ℓ (B (2 * F.local_pair_relation - t * b)) b (2 * F.local_pair_relation - t * b) := by
  have hm : t * b + b ≤ 2 * F.local_pair_relation := by
    have h1 : t + 1 ≤ 2 * F.local_pair_relation / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.local_pair_relation / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.local_pair_relation := Nat.div_mul_le_self _ _
  have h_loc_23988 : PrimePolynomialReduction.local_block_matrix F (t * b) = 1 - PrimePolynomialReduction.local_pair_block_matrix F (t * b) := by
    unfold PrimePolynomialReduction.local_block_matrix PrimePolynomialReduction.local_pair_block_matrix
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have h_loc_13721 : (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (PrimePolynomialReduction.local_pair_block_matrix F (t * b)) ⊥).map
      (PrimePolynomialReduction.local_block_matrix F (t * b)) =
      A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (PrimePolynomialReduction.local_pair_block_matrix F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (PrimePolynomialReduction.local_pair_block_matrix F (t * b)) ⊥).1,
        arithmeticAction_1 (A.pl ℓ).T.W (PrimePolynomialReduction.local_block_matrix F (t * b)) y = y := by
      intro y hy
      have h0 := int_102.Sub.mem_matrix_preimage_iff.1 (int_102.Sub.le_iff_pointwise.1 inf_le_right hy)
      simp only [int_102.Sub.bot_val, Submodule.mem_bot] at h0
      rw [h_loc_23988, matrix_action_sub, one_matrix_action, h0, sub_zero]
    ext x
    rw [int_102.Sub.variable_pow_eq_sum_iff_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (PrimePolynomialReduction.local_pair_block_matrix F (t * b)) ⊥).map F.lie_coordinate_transform).map
          (block_coefficient_matrix_1 F b (t * b)) :=
        int_102.Sub.map_monomial_1 _ (PrimePolynomialReduction.local_direct_sum_bound F ℓ hb h_mem_1178 hB hfin ht)
    _ = (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (PrimePolynomialReduction.local_pair_block_matrix F (t * b)) ⊥).map
          (PrimePolynomialReduction.integer_block_matrix F b (t * b)) := by
        conv_lhs => rw [← h_loc_13721]
        rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible,
          PrimePolynomialReduction.coordinate_transform_mul_matrix F hm]
    _ ≤ _ := PrimePolynomialReduction.model_pair_intersection_bound F ℓ hb h_mem_1178 hB hfin ht

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors
