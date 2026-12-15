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
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_product_iff_columns_rows.1 hx
  refine (mem_coordinate_product_iff _ _).2 fun r => ?_
  have sum : (fun _ : Unit => arithmeticAction_1 M.W (encard_ge_of_short_vector K e e' n) x r) = ∑ q, encard_ge_of_short_vector K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [binary_map_apply_eq_sum]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [encard_ge_of_short_vector]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(mem_coordinate_product_iff _ _).1 (col q.2) q.1, (mem_coordinate_product_iff _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem generated_sublattice_product {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, int_102.GeneratedSublattice 𝒰 Unit (A j)) :
    int_102.GeneratedSublattice 𝒰 J (deriv_eq_sum_of_weighted_sum A) := by
  rw [deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf]
  exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun j _ => (hA j).comap _

theorem factor_degree_add_lt (D : Data_1 M k) (n : ℕ) : D.composite_factor_eq_mul.natDegree + n < n + 2 * D.arithmetic_compatibility_of_three_comparisons + 1 := by
  have deg : D.composite_factor_eq_mul.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ _ _)
  rw [← Finset.mul_sum, ← Data_1.arithmetic_compatibility_of_three_comparisons] at deg
  omega

theorem coefficient_matrix_preimage (D : Data_1 M k) {d n m N : ℕ} (hm : m = min d (2 * D.arithmetic_compatibility_of_three_comparisons)) (hN : N = n + 2 * D.arithmetic_compatibility_of_three_comparisons) :
    D.map_product_le_add_degree_1 (d + 1) (n + 1) = (D.map_product_le_add_degree (m + 1) (N + 1)).exi_108 (rectangular_polynomial_matrix D.composite_factor_eq_mul (n + 1) (N + 1)) := by
  rw [hm, hN, Data_1.map_product_le_add_degree_1, Nat.add_min_add_right, add_right_comm n 1]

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
  simp only [Data_1.composite_factor_eq_mul, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem map_111 (d d' : ℕ) : ((D.map_111 (d + 1)).sum_bilinear_columns_mul_transpose (D'.map_111 (d' + 1))).map (encard_ge_of_short_vector K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.map_111 (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (map_monomial_1 _ (bilinear_columns_mono (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.map_kronecker_eq_product_of_maps (generated_sublattice_product fun _ => h.word v _) (generated_sublattice_product fun _ => h.step_mem v _), ring_map_comp_compatible, h.g', h.g'',
    power_matrix_factorization, ← ring_map_comp_compatible]
  refine map_monomial_1 _ (short_vector_sum_bound (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (h_arg_1029 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (Mri_100.inf_step_le_sum_step_1 ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem map_product_le_add_degree {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.map_product_le_add_degree (d + 1) (n + 1)).sum_bilinear_columns_mul_transpose (D'.map_product_le_add_degree (d' + 1) (n' + 1))).map (encard_ge_of_short_vector K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.map_product_le_add_degree (d + d' + 1) (n + n' + 1) := by
  have word := (D.generated_polynomial_filtrations h.word 0 (d + 1)).2
  have step_mem := (D'.generated_polynomial_filtrations h.step_mem 0 (d' + 1)).2
  refine map_le_iff_le_comap_2.2 (h.prod.bilinear_columns_le_of_pairwise_le (fun _ => word.map _) (fun _ => step_mem.map _) fun i j => ?_)
  rw [← map_le_iff_le_comap_2, ← h.prod.map_kronecker_eq_product_of_maps word step_mem, ring_map_comp_compatible,
    coeff_matrix_mul_kronecker (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← ring_map_comp_compatible, ← pow_add]
  exact (map_monomial_1 _ (h.map_111 d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem map_product_le_add_degree_1 (d d' n n' : ℕ) :
    ((D.map_product_le_add_degree_1 (d + 1) (n + 1)).sum_bilinear_columns_mul_transpose (D'.map_product_le_add_degree_1 (d' + 1) (n' + 1))).map (encard_ge_of_short_vector K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.map_product_le_add_degree_1 (d + d' + 1) (n + n' + 1) := by
  have arithmetic_compatibility_of_three_comparisons := h.arithmetic_compatibility_of_three_comparisons
  have le : min d (2 * D.arithmetic_compatibility_of_three_comparisons) + min d' (2 * D'.arithmetic_compatibility_of_three_comparisons) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.degree_bound_monotone_1 le _)
  rw [coefficient_matrix_preimage D rfl rfl, coefficient_matrix_preimage D' rfl rfl,
    coefficient_matrix_preimage D'' (m := min d (2 * D.arithmetic_compatibility_of_three_comparisons) + min d' (2 * D'.arithmetic_compatibility_of_three_comparisons)) (N := n + 2 * D.arithmetic_compatibility_of_three_comparisons + (n' + 2 * D'.arithmetic_compatibility_of_three_comparisons)) (by omega)
      (by omega), map_le_iff_le_comap_2, matrix_pullback_comp, h.composite_factor_eq_mul, ← coeff_matrix_mul_kronecker (factor_degree_add_lt D n) (factor_degree_add_lt D' n'), ← matrix_pullback_comp]
  exact (tensor_product_bound_le ..).trans (monotone_setoid_comap _ (map_le_iff_le_comap_2.1 (h.map_product_le_add_degree (by omega) (by omega))))

theorem exi_113 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.model_at_level (d + 1)).exi_113 p ⊓ (D'.model_at_level (d' + 1)).exi_113 p ≤ (D''.model_at_level (d + d' + 1)).exi_113 p := by
  rw [D.fiber_eq_map_binary_monomial_1 _ hp, D'.fiber_eq_map_binary_monomial_1 _ hp, D''.fiber_eq_map_binary_monomial_1 _ hp]
  refine le_trans ?_ (map_monomial_1 _ (h.map_product_le_add_degree_1 d d' d d'))
  rw [ring_map_comp_compatible, binary_monomial_row_tensor, ← ring_map_comp_compatible,
    h.prod.map_kronecker_eq_product_of_maps (D.generated_polynomial_filtrations h.word _ _).1 (D'.generated_polynomial_filtrations h.step_mem _ _).1]
  exact fun y hy => mem_map_reindex_iff.2 ⟨fun _ => y (), mem_product_iff_columns_rows.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem con_101 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.exi_107.exi_113 p).step a ⊓ (D'.exi_107.exi_113 p).step b ≤ (D''.exi_107.exi_113 p).step (a + b) := by
  have bot : ∀ E : Data_1 M k, (E.model_at_level 0).exi_113 p = ⊥ := fun E => by rw [E.fiber_eq_map_binary_monomial_1 _ hp, E.filtered_piece_zero_eq_bot, int_102.Sub.map_bot_1]
  simp only [Data_1.binary_monomial_pushforward]
  rcases ha : D.exists_common_coordinate_indexing a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.exists_common_coordinate_indexing b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.exi_113 hp d d').trans (SaturatedSiegelFamilyData.fiber_bound_mono (D''.degree_bound_monotone_1 ?_) p)
  have ceil := Int.ceil_add_le a b
  have arithmetic_compatibility_of_three_comparisons := h.arithmetic_compatibility_of_three_comparisons
  simp only [Data_1.exists_common_coordinate_indexing] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.exi_107.exi_113 p = D.exi_107.exi_113 p ⊞₂ D'.exi_107.exi_113 p :=
  (Mri_100.sum_eq_of_projection_add (h.con_101 hp) (by
    simp only [Data_1.projection_weight_eq_sum_1 _ hp, h.z, Mri_100.filtration_sum_projection, Finset.sum_add_distrib, le_refl])).symm
end SmoothHomogeneousPresentation

end PolynomialMatrixFamilies
end weighted_atlas_transform
end Ari_102
