module

public import P.ProjectiveImageCriterion_M17294
public import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.InvariantSubspace
open int_102 int_102.Sub Fin_101
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : int_102.{u} R}

theorem mem_product_iff_columns_rows {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : arithmeticAction_1 M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    matrix_action_eq_reindex Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans (h ▸ mem_weighted_product_iff))

theorem tensor_swap_matrix (S : M.Sub ι) (T : M.Sub κ) :
    T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 (complexity_select_option R (Equiv.prodComm ι κ)) :=
  ext_apply_of_mem fun x => by rw [mem_selection_preimage_iff, mem_product_iff_columns_rows, mem_product_iff_columns_rows]; exact and_comm

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).sum_bilinear_columns_mul_transpose T = ⊥ :=
  ext_apply_of_mem fun x => by
    simp only [mem_product_iff_columns_rows, mem_bot_of_empty_variables]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def amplify_matrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem arithmetic_action_amplify (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction_1 M.W (amplify_matrix κ t) x p = arithmeticAction_1 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [amplify_matrix, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem map_amplify_matrix_mul (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (amplify_matrix κ t)).map (amplify_matrix κ s) = X.map (amplify_matrix κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      arithmeticAction_1 M.W (amplify_matrix κ s * amplify_matrix κ t) y = arithmeticAction_1 M.W (amplify_matrix κ (s * t)) y := by
    funext p; simp only [matrix_mul_action_eq_comp_apply, arithmetic_action_amplify]
  rw [ring_map_comp_compatible]
  exact ext_apply_of_mem fun y => by simp only [variable_pow_eq_sum_iff_map, h]

theorem map_tensor_le_product_map (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t) ≤ (S.map t).sum_bilinear_columns_mul_transpose T := by
  rw [le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  rw [mem_product_iff_columns_rows] at hx ⊢
  refine ⟨fun k => variable_pow_eq_sum_iff_map.2 ⟨_, hx.1 k, funext fun j => (arithmetic_action_amplify t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => arithmeticAction_1 M.W (amplify_matrix κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [arithmetic_action_amplify, binary_map_apply_eq_sum]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem tensor_inter_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.sum_bilinear_columns_mul_transpose T ⊓ exi_108 (amplify_matrix κ t) ⊥ = (S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T :=
  ext_apply_of_mem fun x => by
    have h : arithmeticAction_1 M.W (amplify_matrix κ t) x = 0 ↔ ∀ k, arithmeticAction_1 M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, arithmetic_action_amplify, Pi.zero_apply]
      exact forall_comm
    simp only [mem_inf_iff_1, mem_product_iff_columns_rows, mem_matrix_preimage_iff, mem_bot_of_empty_variables, h, forall_and]
    tauto

theorem map_block_kernel_eq_map_projection [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ exi_108 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ exi_108 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, matrix_pullback_comp, Matrix.fromCols_mul_fromRows, ring_map_comp_compatible, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [arithmetic_action_from_rows, arithmetic_action_from_rows, mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (mem_inf_iff_1.1 hx).2), zero_matrix_action]

theorem inf_kernel_from_rows (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ exi_108 k ⊥ ⊓ exi_108 p ⊥ = n ⊓ exi_108 (Matrix.fromRows k p) ⊥ :=
  ext_apply_of_mem fun x => by
    simp [arithmetic_action_from_rows, funext_iff, Sum.forall, and_assoc]

theorem matrix_submodule_pullback_identity [DecidableEq ι'] :
    exi_108 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  ext_apply_of_mem fun x => by
    simp [arithmetic_action_from_rows, funext_iff, Sum.forall]

end Elements

section h_arg_10039
variable {M : Fin_101.{u} R}

theorem submodule_pair_multiplier (S : M.Sub ι) (T : M.Sub κ) :
    eta_100 (M := M) (T.sum_bilinear_columns_mul_transpose S) = eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) := by
  rw [tensor_swap_matrix]; exact subspace_reindex_of_indicator _ _

def submodule_comparison (T : M.Sub κ) (S : M.Sub ι) : Prop := eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = eta_100 S * eta_100 T

theorem tensor_matrix_rank (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) =
      eta_100 (M := M) ((S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t)) + eta_100 (M := M) ((S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T) := by
  rw [← tensor_inter_kernel]; exact weight_eq_map_add_inf_ker _ _

variable {T : M.Sub κ}

theorem matrix_image_comparison_of_kernel (t : Matrix ι' ι R) {S : M.Sub ι} (hS : submodule_comparison T S)
    (hK : submodule_comparison T (S ⊓ exi_108 t ⊥)) :
    eta_100 (M := M) ((S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t)) = eta_100 (M := M) (S.map t) * eta_100 T := by
  have h := congrArg (· * eta_100 T) (weight_eq_map_add_inf_ker (M := M) t S)
  simp only [InvariantSubspace.submodule_comparison] at hS hK h
  linarith [tensor_matrix_rank t S T]

theorem submodule_comparison_kernel_image (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : submodule_comparison T n)
    (hK : submodule_comparison T (n ⊓ exi_108 (π * q) ⊥)) (hq : submodule_comparison T (n.map q)) :
    eta_100 (M := M) ((n.map q ⊓ exi_108 π ⊥).sum_bilinear_columns_mul_transpose T) ≤ eta_100 (M := M) (n.map q ⊓ exi_108 π ⊥) * eta_100 T := by
  have h1 := matrix_image_comparison_of_kernel (π * q) hn hK
  rw [← map_amplify_matrix_mul] at h1
  have h2 := subspace_measure_strict_mono.monotone (map_monomial_1 (amplify_matrix κ π) (map_tensor_le_product_map q n T))
  have h3 := congrArg (· * eta_100 T) (weight_eq_map_add_inf_ker (M := M) π (n.map q))
  simp only [InvariantSubspace.submodule_comparison, ring_map_comp_compatible] at hq h3
  linarith [tensor_matrix_rank π (n.map q) T]

theorem submodule_comparison_block_matrix {n : M.Sub ι}
    (hom_polynomial_submodule : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), submodule_comparison T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), submodule_comparison T (n ⊓ exi_108 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : submodule_comparison T ((n ⊓ exi_108 k ⊥).map p) := by
  classical
  set X := (n ⊓ exi_108 k ⊥).map p
  have hn : submodule_comparison T n := by simpa [Sub.map_one_1] using hom_polynomial_submodule (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← inf_kernel_from_rows] at hK
  have ge := subspace_measure_strict_mono.monotone (map_tensor_le_product_map p (n ⊓ exi_108 k ⊥) T)
  rw [matrix_image_comparison_of_kernel p (kernels k) hK] at ge
  have le := submodule_comparison_kernel_image (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (hom_polynomial_submodule _)
  rw [map_block_kernel_eq_map_projection, subspace_bound_of_trivial_kernel matrix_submodule_pullback_identity] at le
  have e := tensor_matrix_rank (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [matrix_submodule_pullback_identity, inf_bot_eq, bot_tensor, bottom_weight_eq_zero, add_zero] at e
  have m := subspace_measure_strict_mono.monotone
    (map_tensor_le_product_map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end h_arg_10039

end Ari_102.FiniteConfigurations.InvariantSubspace
