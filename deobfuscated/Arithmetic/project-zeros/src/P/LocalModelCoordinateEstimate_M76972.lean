module

public import P.ModelPairSubobject_M62985
public import P.RelEqMapAddKernel_M41945
public import P.CastIntMatrixFromCols_M85005
public import P.ExistsMapOfAevalEqZeroIff_M96037
public import P.ProdScaledConjugatesEqMinpoly_M54467
public import P.CastPolynomialCoefficientMatrix_M57306
public import P.PadicValIntProd_M40393

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomial_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial PolynomialPrimeFactors
open scoped ENNReal

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem local_model_coordinate_estimate (ℓ : Nat.Primes) {𝔟 : SaturatedSiegelFamilyData A.M} (h_loc_701 : 𝔟.polynomial_measure_principle) {b i : ℕ}
    (hb : 1 ≤ b) (pri_105 : b ≤ i) (hi : i ≤ 2 * F.local_pair_relation) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (int_102.Sub.wei_100 fun v => A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b))
          ((A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e)).map (F.block_integer_matrix b e) ⊔
            int_102.Sub.wei_100 fun v => (A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b)).map
              (rectangular_polynomial_matrix (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.exi_111 := rel_100 h_loc_701
  have h_mem_1801 : ∀ m, 0 ≤ F.prime_coordinate_weight_2 ℓ m := fun m => by unfold IntegralNodeData.prime_coordinate_weight_2; positivity
  have h_loc_11950 : ∀ m : Fin k, 0 ≤ com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => com_125.valuation_exponent_nonneg ℓ h_loc_701 _ _
  choose f' c hc0 h_le_1258 hqf using fun m => exists_truncated_inverse F ℓ pri_105 hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.prime_coordinate_weight_2 ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [h_mem_1801 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, h_le_3439⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.prime_coordinate_weight_2 ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.prime_coordinate_weight_2 ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have exi_115 : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.exi_111 - com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.exi_111 (local_model_submodule_1 F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (node_valuation_exponent_bound F ℓ h_loc_701 b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 exi_115
  have h_loc_108 := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, local_polynomial_subspace F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.prime_congruence_1 ℓ _).1.1
  have hB : local_model_submodule F ℓ 𝔟 b (E + k * b) ⊔ local_model_submodule_2 F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.matrix_mem_1 _ _ (A.prime_congruence_1 ℓ _).1.1)
      (coordinate_product_mem _ _ fun v => (A.pl ℓ).T.matrix_mem_1 _ _ (hJC v))
  have h_loc_13168 := sup_le (prime_piece_le_polynomial_space F ℓ 𝔟 b (E + k * b)) (local_model_le_polynomial_space F ℓ 𝔟 b i)
  have hsplit := intertwining_intersection_bound (A.pl ℓ).T (local_polynomial_subspace F ℓ 𝔟 b) hJC hB h_loc_13168 _
    (fun m => local_coefficient_matrix_bound F ℓ 𝔟 pri_105 (e' := E) (e := E + k * b) le_rfl m)
  have ind_103 : ∀ m : Fin k, (A.pl ℓ).T.rel (local_polynomial_subspace F ℓ 𝔟 b m)
      ((local_model_submodule_1 F ℓ 𝔟 b E m ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (local_integer_polynomial F b i m) b b)).map
        (rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((indexed_integer_polynomial F b m).coeff 0) * (b * 𝔟.exi_111)) +
        ENNReal.ofReal (F.prime_coordinate_weight_2 ℓ m * (com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (polynomial_congruence_of_constant_ne_zero F ℓ h_loc_701 m ((A.pl ℓ).T.matrix_mem_1 _ _ (A.prime_congruence_1 ℓ _).1.1)
      (image_le_local_polynomial_subspace F ℓ 𝔟 b E m) (indexed_integer_polynomial F b m) (local_integer_polynomial F b i m) (f' m) (aux_factor_constant_ne_zero F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h_loc_108 m
    have h3 : 0 ≤ com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [h_loc_11950 m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.exi_111 - (A.pl ℓ).T.exi_111 (local_model_submodule_1 F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.prime_coordinate_weight_2 ℓ m * (com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (h_le_1258 m) h3
  have h_loc_17797 : ∑ m, (padicValInt ℓ ((indexed_integer_polynomial F b m).coeff 0) : ℝ) * (b * 𝔟.exi_111) =
      𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) := by
    rw [← Finset.sum_mul, padic_val_aux_constant F ℓ b]
    ring
  have h_loc_4651 : ∑ m, F.prime_coordinate_weight_2 ℓ m * (com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.prime_coordinate_weight_2 ℓ m ≤ ε := by
      rw [← h_le_3439]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.prime_coordinate_weight_2 ℓ m * (com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.prime_coordinate_weight_2 ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (int_102.Sub.wei_100 (local_polynomial_subspace F ℓ 𝔟 b)) (local_model_submodule F ℓ 𝔟 b (E + k * b) ⊔ local_model_submodule_2 F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => ind_103 m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (h_mem_1801 m) (by linarith [h_loc_11950 m])),
    h_loc_17797, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal h_loc_4651).trans ENNReal.ofReal_add_le)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomial_1
