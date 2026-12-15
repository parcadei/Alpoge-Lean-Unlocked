module
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.MemProductIffColumnsRows_M31930
public import P.EncardGeOfShortVector_M51964
import P.ResidueCongrMul_M85138
import P.SubspaceBoundOfTrivialKernel_M18360
import P.InfStepLeSumStep_M77897

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialMatrixFamilies
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem short_vector_sum_bound {U U' h_arg_1029 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ h_arg_1029 (i + j)) (e e' n : ℕ) :
    ((deriv_eq_sum_of_weighted_sum fun i : Fin e => U i).sum_bilinear_columns_mul_transpose (deriv_eq_sum_of_weighted_sum fun j : Fin e' => U' j)).map (encard_ge_of_short_vector K e e' n) ≤
      deriv_eq_sum_of_weighted_sum fun r : Fin n => h_arg_1029 r := by
  refine int_102.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (h_arg_1029 (q.1 + q.2)).1 := fun q =>
    int_102.Sub.le_iff_pointwise.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(mem_coordinate_product_iff _ _).1 ((mem_product_iff_columns_rows.1 hx).1 q.2) q.1, (mem_coordinate_product_iff _ _).1 ((mem_product_iff_columns_rows.1 hx).2 q.1) q.2⟩)
  refine (mem_coordinate_product_iff _ _).2 fun r => ?_
  rw [show (fun _ : Unit => arithmeticAction_1 M.W (encard_ge_of_short_vector K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [binary_map_apply_eq_sum, encard_ge_of_short_vector, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem generated_sublattice_product {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, int_102.GeneratedSublattice 𝒰 Unit (A j)) :
    int_102.GeneratedSublattice 𝒰 J (deriv_eq_sum_of_weighted_sum A) := by
  rw [deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf]
  exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun j _ => int_102.GeneratedSublattice.comap _ (hA j)

theorem factor_degree_add_lt (D : Data_1 M k) (n : ℕ) : D.composite_factor_eq_mul.natDegree + n < n + 2 * D.arithmetic_compatibility_of_three_comparisons + 1 := by
  have : D.composite_factor_eq_mul.natDegree ≤ 2 * D.arithmetic_compatibility_of_three_comparisons := by
    rw [Data_1.composite_factor_eq_mul, Data_1.arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)
  omega

theorem coefficient_matrix_preimage (D : Data_1 M k) {d n m N : ℕ} (hm : m = min d (2 * D.arithmetic_compatibility_of_three_comparisons)) (hN : N = n + 2 * D.arithmetic_compatibility_of_three_comparisons) :
    D.map_product_le_add_degree_1 (d + 1) (n + 1) = (D.map_product_le_add_degree (m + 1) (N + 1)).exi_108 (rectangular_polynomial_matrix D.composite_factor_eq_mul (n + 1) (N + 1)) := by
  subst hm hN
  simp only [Data_1.map_product_le_add_degree_1]
  rw [show min (d + 1) (2 * D.arithmetic_compatibility_of_three_comparisons + 1) = min d (2 * D.arithmetic_compatibility_of_three_comparisons) + 1 by omega,
    show n + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons = n + 2 * D.arithmetic_compatibility_of_three_comparisons + 1 by omega]

private theorem step_map_symmetric_power (D : Data_1 M k) (v : Fin k) (e : ℕ) :
    D.map_111 e ≤ (deriv_eq_sum_of_weighted_sum fun j : Fin e => (D.z v).step (D.R v - j)).map (symmetric_power_matrix (D.g v) e) :=
  iInf_le (fun w => (deriv_eq_sum_of_weighted_sum fun j : Fin e => (D.z w).step (D.R w - j)).map (symmetric_power_matrix (D.g w) e)) v

private theorem index_le_bound_sub_degree (D : Data_1 M k) {a : ℝ} {d : ℕ} (h : D.exists_common_coordinate_indexing a = d + 1) : a ≤ D.arithmetic_compatibility_of_three_comparisons - d := by
  have : ⌈a⌉ ≤ (D.arithmetic_compatibility_of_three_comparisons : ℤ) - d := by simp only [Data_1.exists_common_coordinate_indexing] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem unit_selection_matrix (S T : M.Sub Unit) : S ⊓ T ≤ (S.sum_bilinear_columns_mul_transpose T).map (complexity_select_option K fun _ : Unit => ((), ())) :=
  int_102.Sub.le_iff_pointwise.2 fun u hu => int_102.Sub.mem_map_reindex_iff.2
    ⟨fun _ => u (), mem_product_iff_columns_rows.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure SmoothHomogeneousPresentation (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data_1 M k) : Prop where
  prod : subobject_family_relation_1 𝒰 𝒰'
  word : ∀ v a, int_102.GeneratedSublattice 𝒰 Unit ((D.z v).step a)
  step_mem : ∀ v a, int_102.GeneratedSublattice 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace SmoothHomogeneousPresentation
variable {D D' D'' : Data_1 M k} (h : SmoothHomogeneousPresentation 𝒰 𝒰' D D' D'')
include h

theorem arithmetic_compatibility_of_three_comparisons : D''.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + D'.arithmetic_compatibility_of_three_comparisons := by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, h.R, Finset.sum_add_distrib]

theorem composite_factor_eq_mul : D''.composite_factor_eq_mul = D.composite_factor_eq_mul * D'.composite_factor_eq_mul := by
  simp only [Data_1.composite_factor_eq_mul, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem map_111 (d d' : ℕ) : ((D.map_111 (d + 1)).sum_bilinear_columns_mul_transpose (D'.map_111 (d' + 1))).map (encard_ge_of_short_vector K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.map_111 (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (Mri_100.inf_step_le_sum_step_1 _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (map_monomial_1 _ (bilinear_columns_mono (step_map_symmetric_power D v _) (h.g' ▸ step_map_symmetric_power D' v _))).trans ?_
  rw [← h.prod.map_kronecker_eq_product_of_maps (generated_sublattice_product fun j => h.word v _) (generated_sublattice_product fun j => h.step_mem v _), ring_map_comp_compatible,
    power_matrix_factorization, ← ring_map_comp_compatible, h.g'']
  exact map_monomial_1 _ (short_vector_sum_bound (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (h_arg_1029 := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem map_product_le_add_degree {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.map_product_le_add_degree (d + 1) (n + 1)).sum_bilinear_columns_mul_transpose (D'.map_product_le_add_degree (d' + 1) (n' + 1))).map (encard_ge_of_short_vector K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.map_product_le_add_degree (d + d' + 1) (n + n' + 1) := by
  have hW := (D.generated_polynomial_filtrations h.word 0 (d + 1)).2
  have hW' := (D'.generated_polynomial_filtrations h.step_mem 0 (d' + 1)).2
  simp only [Data_1.map_product_le_add_degree]
  rw [map_le_iff_le_comap_2]
  refine h.prod.bilinear_columns_le_of_pairwise_le (fun i => int_102.GeneratedSublattice.map _ hW) (fun i => int_102.GeneratedSublattice.map _ hW') fun i i' => ?_
  rw [← map_le_iff_le_comap_2, ← h.prod.map_kronecker_eq_product_of_maps hW hW', ring_map_comp_compatible,
    coeff_matrix_mul_kronecker (by simp; omega) (by simp; omega), ← ring_map_comp_compatible, ← pow_add]
  exact (map_monomial_1 _ (h.map_111 d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem map_product_le_add_degree_1 (d d' n n' : ℕ) :
    ((D.map_product_le_add_degree_1 (d + 1) (n + 1)).sum_bilinear_columns_mul_transpose (D'.map_product_le_add_degree_1 (d' + 1) (n' + 1))).map (encard_ge_of_short_vector K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.map_product_le_add_degree_1 (d + d' + 1) (n + n' + 1) := by
  have hR := h.arithmetic_compatibility_of_three_comparisons
  refine le_trans ?_ (D''.degree_bound_monotone_1
    (show min d (2 * D.arithmetic_compatibility_of_three_comparisons) + min d' (2 * D'.arithmetic_compatibility_of_three_comparisons) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [coefficient_matrix_preimage D rfl rfl, coefficient_matrix_preimage D' rfl rfl, coefficient_matrix_preimage D'' (d := min d (2 * D.arithmetic_compatibility_of_three_comparisons) + min d' (2 * D'.arithmetic_compatibility_of_three_comparisons))
    (n := n + n') (m := min d (2 * D.arithmetic_compatibility_of_three_comparisons) + min d' (2 * D'.arithmetic_compatibility_of_three_comparisons)) (N := n + 2 * D.arithmetic_compatibility_of_three_comparisons + (n' + 2 * D'.arithmetic_compatibility_of_three_comparisons))
    (by omega) (by omega)]
  rw [← map_le_iff_le_comap_2, ring_map_comp_compatible, h.composite_factor_eq_mul, ← coeff_matrix_mul_kronecker (factor_degree_add_lt D n) (factor_degree_add_lt D' n'), ← ring_map_comp_compatible]
  exact (map_monomial_1 _ ((map_tensor_le_product_map _ _ _ _).trans (bilinear_columns_mono (map_le_iff_le_comap_2.2 le_rfl) (map_le_iff_le_comap_2.2 le_rfl)))).trans
    (h.map_product_le_add_degree (by omega) (by omega))

theorem exi_113 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.model_at_level (d + 1)).exi_113 p ⊓ (D'.model_at_level (d' + 1)).exi_113 p ≤ (D''.model_at_level (d + d' + 1)).exi_113 p := by
  rw [D.fiber_eq_map_binary_monomial_1 _ hp, D'.fiber_eq_map_binary_monomial_1 _ hp, D''.fiber_eq_map_binary_monomial_1 _ hp]
  refine (unit_selection_matrix _ _).trans ?_
  rw [← h.prod.map_kronecker_eq_product_of_maps (D.generated_polynomial_filtrations h.word _ _).1 (D'.generated_polynomial_filtrations h.step_mem _ _).1, ring_map_comp_compatible, ← binary_monomial_row_tensor,
    ← ring_map_comp_compatible]
  exact map_monomial_1 _ (h.map_product_le_add_degree_1 d d' d d')

theorem con_101 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.exi_107.exi_113 p).step a ⊓ (D'.exi_107.exi_113 p).step b ≤ (D''.exi_107.exi_113 p).step (a + b) := by
  rw [D.binary_monomial_pushforward, D'.binary_monomial_pushforward]
  rcases h1 : D.exists_common_coordinate_indexing a with _ | d
  · simp [D.fiber_eq_map_binary_monomial_1 0 hp, D.filtered_piece_zero_eq_bot]
  rcases h2 : D'.exists_common_coordinate_indexing b with _ | d'
  · simp [D'.fiber_eq_map_binary_monomial_1 0 hp, D'.filtered_piece_zero_eq_bot]
  have hc : D''.exists_common_coordinate_indexing ((D''.arithmetic_compatibility_of_three_comparisons : ℝ) - d - d') = d + d' + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show ((D''.arithmetic_compatibility_of_three_comparisons : ℝ) - d - d') = (((D''.arithmetic_compatibility_of_three_comparisons : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.exi_113 hp d d').trans ?_
  rw [← hc, ← D''.binary_monomial_pushforward]
  exact (D''.exi_107.exi_113 p).anti (by rw [h.arithmetic_compatibility_of_three_comparisons]; push_cast; linarith [index_le_bound_sub_degree D h1, index_le_bound_sub_degree D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.exi_107.exi_113 p = D.exi_107.exi_113 p ⊞₂ D'.exi_107.exi_113 p := by
  refine (Mri_100.sum_eq_of_projection_add (h.con_101 hp) (le_of_eq ?_)).symm
  rw [D''.projection_weight_eq_sum_1 hp, D.projection_weight_eq_sum_1 hp, D'.projection_weight_eq_sum_1 hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, Mri_100.filtration_sum_projection]
end SmoothHomogeneousPresentation

end PolynomialMatrixFamilies
end weighted_atlas_transform
end Ari_102
