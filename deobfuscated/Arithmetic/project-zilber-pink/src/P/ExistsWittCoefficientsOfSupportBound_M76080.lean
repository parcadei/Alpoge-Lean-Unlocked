module
public import P.BoundedAevalOfCommonDenominator_M77634
public import P.DataReindexShift_M26028
import P.PowUnit_M60539

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

def scaled_pair_sum (D : Data_1 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := bounded_aeval_of_common_denominator ((D.z v).step a)

private theorem projective_point_matrix_coe (a : K) : projective_point_matrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : Data_1 M k} {b : Fin k → K}
theorem antitone_scaled_pair_sum (v : Fin k) : Antitone (scaled_pair_sum D v) := fun _ _ h => complexity_bound_mono ((D.z v).anti (Int.cast_le.2 h))
theorem scaled_pair_sum_eq_bot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : scaled_pair_sum D v a = ⊥ := by
  have hle := int_102.Sub.le_iff_pointwise.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (mem_unit_submodule_iff.1 hx)

variable (hg : ∀ v, D.g v = projective_point_matrix (b v : OnePoint K))
include hg
theorem injective_of_projective_separation : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, projective_point_matrix_coe, h] using D.exists_uniform_weight_relation hvw
theorem composite_factor_eq_double_auxiliary : D.composite_factor_eq_mul = univariate_auxiliary_polynomial b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, projective_point_matrix_coe, matrix_row_polynomial, sub_eq_add_neg]
theorem mem_product_filtration_iff {e : ℕ} {x : Fin e → M.W} : x ∈ (D.map_111 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ scaled_pair_sum D v (D.R v - (j : ℕ))) ∧ arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e) u = x := by
  rw [Data_1.map_111, ← Finset.inf_univ_eq_iInf, int_102.Sub.finset_inf_val, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, int_102.Sub.variable_pow_eq_sum_iff_map]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [mem_coordinate_product_iff, scaled_pair_sum, mem_unit_submodule_iff]
  push_cast
  rfl

theorem filtered_section_of_degree_mem {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.map_111 e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    FilteredRationalSection b (scaled_pair_sum D) c ((cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R))⁻¹ • exists_map_of_aeval_eq_zero_iff K e x) := by
  refine ⟨fun v => ?_, fun s hs => place_subalgebra_closed_under_scaling (inv_mem_of_residue_ne_zero (auxiliary_eval_ne_zero D.R hs))
    (by rw [initial_term_apply]; exact sum_mem fun i _ => tensor_mem_place_subalgebra (polynomial_mem_finite_point_atlas s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_product_filtration_iff hg).1 hx v
    obtain ⟨q, tan_101, h_loc_3991⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
    rw [shifted_tensor_expansion, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R))⁻¹ * cont_diff_and_polynomial_of_linear_generators ((X - C (b v)) ^ (j : ℕ)) =
        exists_universal_support_polynomial (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (cont_diff_and_polynomial_of_linear_generators q)⁻¹ := by
      rw [h_loc_3991, map_mul, map_pow, map_pow, transform_linear_factor, neg_sub, zpow_sub₀ (universal_support_ne_zero _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact scaled_tensor_mem_lie_embedding _ (inv_mem_of_residue_ne_zero tan_101) (hu j)
  · rw [smul_smul, initial_term_apply, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine tensor_mem_place_subalgebra (linear_generators_mem_chart_at_infinity c (auxiliary_polynomial_ne_zero_1 b D.R) ?_) trivial
    rw [natDegree_X_pow, nat_degree_auxiliary_polynomial]
    simp only [Data_1.arithmetic_compatibility_of_three_comparisons] at hc
    omega

theorem initial_term_mem_gen {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.map_111 e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    exists_map_of_aeval_eq_zero_iff K e x ∈ gen b (scaled_pair_sum D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 _ _)))).1
    (Submodule.subset_span (s := {w | FilteredRationalSection b (scaled_pair_sum D) c w}) (filtered_section_of_degree_mem hg hx hc))

theorem initial_term_mem_gen_of_le {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.map_product_le_add_degree e e').1) {c : ℤ}
    (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) : exists_map_of_aeval_eq_zero_iff K e' x ∈ gen b (scaled_pair_sum D) c := by
  rw [Data_1.map_product_le_add_degree, Fin_101.coe_finite_isup] at hx
  refine Submodule.iSup_induction _ (motive := fun x => exists_map_of_aeval_eq_zero_iff K e' x ∈ gen b (scaled_pair_sum D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [initial_term_smul (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (initial_term_mem_gen hg hx0 hc)

theorem initial_term_mem_gen_diagonal {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.map_product_le_add_degree_1 e e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    exists_map_of_aeval_eq_zero_iff K e y ∈ gen b (scaled_pair_sum D) c := by
  have h := initial_term_mem_gen_of_le hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.arithmetic_compatibility_of_three_comparisons))) hy
    (c := c) (by push_cast; omega)
  rw [initial_term_smul (le_of_eq (by rw [composite_factor_eq_double_auxiliary hg, nat_degree_auxiliary_polynomial, Data_1.arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (ne_zero_of_norm_le_mul (composite_factor_eq_double_auxiliary hg ▸ auxiliary_polynomial_ne_zero_1 _ _))).1 h

theorem local_coeff_mem_filtration {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ CompatibleLieEmbedding (b v) (scaled_pair_sum D v))
    (h : ∑ j : Fin e, cont_diff_and_polynomial_of_linear_generators ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w) (j : Fin e) :
    u j ∈ scaled_pair_sum D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, h_loc_20884, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have h_le_170 : ∀ y ∈ scaled_pair_sum D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := scaled_coordinate_regular (antitone_scaled_pair_sum v) h_le_170 hw
  obtain ⟨q, -, h_loc_3991⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
  have co_mul_vec_eq_map_of_real_mul_vec := congrArg (co φ) h
  rw [fourier_coeff_sum_smul, LinearMap.map_smul, h_loc_3991, map_mul, map_pow, transform_linear_factor, smul_eq_mul] at co_mul_vec_eq_map_of_real_mul_vec
  have hR : exists_universal_support_polynomial (b v) ^ D.R v = exists_universal_support_polynomial (b v) ^ ((j : ℕ) + 1) * exists_universal_support_polynomial (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (universal_support_ne_zero _)]; congr 1; push_cast; ring
  refine h_loc_20884 (coeff_zero_of_higher_divisibility (fun i => φ (u i)) j (polynomial_dvd_of_rational_factor (mul_mem (polynomial_mem_finite_point_atlas _ q) hO) ?_))
  rw [co_mul_vec_eq_map_of_real_mul_vec, hR]; ring

variable [IsAlgClosed K]
theorem exists_initial_term_of_filtered_section {c : ℤ} {w} (hw : FilteredRationalSection b (scaled_pair_sum D) c w) {e : ℕ} (he : (D.arithmetic_compatibility_of_three_comparisons : ℤ) < c + e) :
    ∃ x ∈ (D.map_111 e).1, exists_map_of_aeval_eq_zero_iff K e x = cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w := by
  have hP := ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 b D.R)
  have hreg : ∀ s : K, cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w ∈ place_subalgebra_1 (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, h_loc_3991⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
      rw [h_loc_3991, map_mul, map_pow, transform_linear_factor, mul_comm, mul_smul]
      exact place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas _ _) (exists_power_smul_mem_place_subalgebra (scaled_pair_sum_eq_bot v) (hw.node v))
    · exact place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := exists_embedding_of_subset hreg
  have hinf : (RatFunc.X ^ c * (cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R))⁻¹) • exists_map_of_aeval_eq_zero_iff K e0 y ∈ place_subalgebra_1 OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := denominator_degree_constraint y (auxiliary_polynomial_ne_zero_1 b D.R) (by rw [nat_degree_auxiliary_polynomial]; exact he) hinf
  refine ⟨x, (mem_product_filtration_iff hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hlo_120 : arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e)
      (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [matrix_action_comp_1, ← symmetric_power_matrix_mul, show projective_point_matrix ((-b v : K) : OnePoint K) * projective_point_matrix (b v : OnePoint K) = 1 by
      simp [projective_point_matrix_coe, Matrix.one_fin_two], symmetric_power_matrix_one, one_matrix_action]
  refine ⟨_, fun j => local_coeff_mem_filtration hg v (hw.node v) ?_ j, hlo_120⟩
  rw [← shifted_tensor_expansion, hlo_120, hx, hy]

theorem specialization_mem_bounded_eval {c : ℤ} {w} (hw : w ∈ gen b (scaled_pair_sum D) c) {s : K} {x : M.W} (hx : specializes_to s w x) :
    x ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step c) := by
  have hle : gen b (scaled_pair_sum D) c ≤ clear (D.model_at_level (D.exists_common_coordinate_indexing c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := exists_initial_term_of_filtered_section hg hw' (e := D.exists_common_coordinate_indexing c) (by simp only [Data_1.exists_common_coordinate_indexing, Int.ceil_intCast]; omega)
    exact ⟨univariate_auxiliary_polynomial b D.R, auxiliary_polynomial_ne_zero_1 _ _, D.exists_common_coordinate_indexing c, y, int_102.Sub.le_iff_pointwise.1 (D.degree_piece_le_of_le le_rfl) hy, hy'.symm⟩
  rw [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact specializes_mem_fiber (D.model_at_level (D.exists_common_coordinate_indexing c)) (hle hw) hx

theorem exists_witt_coefficients_of_support_bound {c : ℤ} {s : K} {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step c)) :
    ∃ w ∈ gen b (scaled_pair_sum D) c, specializes_to s w x := by
  rw [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1] at hx
  change x ∈ bounded_aeval_of_common_denominator ((D.model_at_level (D.exists_common_coordinate_indexing c)).exi_113 (s, 1)) at hx
  rw [Data_1.fiber_eq_map_binary_monomial_1 _ _ (by simp : ((s, 1) : K × K) ≠ 0), mem_unit_submodule_iff, int_102.Sub.variable_pow_eq_sum_iff_map] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨exists_map_of_aeval_eq_zero_iff K (D.exists_common_coordinate_indexing c) y, ?_, ?_⟩
  · by_cases h : c + (D.exists_common_coordinate_indexing c : ℤ) ≤ D.arithmetic_compatibility_of_three_comparisons + 1
    · exact initial_term_mem_gen_diagonal hg hy h
    · have h0 : D.exists_common_coordinate_indexing c = 0 := by simp only [Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] at h ⊢; omega
      rw [initial_term_apply, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using binary_monomial_action_initial_term s (D.exists_common_coordinate_indexing c) y

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
