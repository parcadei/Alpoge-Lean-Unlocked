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
  refine and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans ?_)
  rw [matrix_action_eq_reindex Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_weighted_product_iff

theorem tensor_swap_matrix (S : M.Sub ι) (T : M.Sub κ) : T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 (complexity_select_option R (Equiv.prodComm ι κ)) :=
  ext_apply_of_mem fun _ => mem_product_iff_columns_rows.trans <| and_comm.trans <| Iff.symm <| mem_selection_preimage_iff.trans mem_product_iff_columns_rows

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).sum_bilinear_columns_mul_transpose T = ⊥ :=
  bot_unique fun _ hx => mem_bot_of_empty_variables.2 <| funext fun p => congrFun (mem_bot_of_empty_variables.1 ((mem_product_iff_columns_rows.1 hx).1 p.2)) p.1

open Classical in
def amplify_matrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem arithmetic_action_amplify (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction_1 M.W (amplify_matrix κ t) x p = arithmeticAction_1 M.W t (fun i => x (i, p.2)) p.1 := by
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [amplify_matrix, hk.symm]) (by simp)]
  simp [amplify_matrix]

theorem map_amplify_matrix_mul (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (amplify_matrix κ t)).map (amplify_matrix κ s) = X.map (amplify_matrix κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      arithmeticAction_1 M.W (amplify_matrix κ s) (arithmeticAction_1 M.W (amplify_matrix κ t) x) = arithmeticAction_1 M.W (amplify_matrix κ (s * t)) x := fun x => by
    funext p
    simp only [arithmetic_action_amplify, matrix_mul_action_eq_comp_apply]
  refine ext_apply_of_mem fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem map_tensor_le_product_map (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t) ≤ (S.map t).sum_bilinear_columns_mul_transpose T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_product_iff_columns_rows.1 hx
  simp only [mem_product_iff_columns_rows, arithmetic_action_amplify]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => arithmeticAction_1 M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [binary_map_apply_eq_sum]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem tensor_inter_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.sum_bilinear_columns_mul_transpose T ⊓ exi_108 (amplify_matrix κ t) ⊥ = (S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T :=
  ext_apply_of_mem fun x => by
    simp only [mem_inf_iff_1, mem_product_iff_columns_rows, mem_matrix_preimage_iff, mem_bot_of_empty_variables, funext_iff, arithmetic_action_amplify, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem map_block_kernel_eq_map_projection [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ exi_108 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ exi_108 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, matrix_pullback_comp, ring_map_comp_compatible]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have sta_101 : ∀ x ∈ (n ⊓ exi_108 k ⊥).1,
      arithmeticAction_1 M.W (Matrix.fromRows k p) x = arithmeticAction_1 M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [arithmetic_action_from_rows, arithmetic_action_from_rows, zero_matrix_action, mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2)]
  exact ext_apply_of_mem fun y => exists_congr fun x => and_congr_right fun hx => by rw [sta_101 x hx]

theorem inf_kernel_from_rows (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ exi_108 k ⊥ ⊓ exi_108 p ⊥ = n ⊓ exi_108 (Matrix.fromRows k p) ⊥ :=
  ext_apply_of_mem fun x => by
    simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_rows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem matrix_submodule_pullback_identity [DecidableEq ι'] :
    exi_108 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => mem_bot_of_empty_variables.2 <| funext fun i => by
    simpa [arithmetic_action_from_rows] using congrFun (mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx)) (.inr i)

end Elements

section h_arg_10039
variable {M : Fin_101.{u} R}

theorem submodule_pair_multiplier (S : M.Sub ι) (T : M.Sub κ) : eta_100 (M := M) (T.sum_bilinear_columns_mul_transpose S) = eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) := by
  rw [tensor_swap_matrix, subspace_reindex_of_indicator]

def submodule_comparison (T : M.Sub κ) (S : M.Sub ι) : Prop := eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = eta_100 S * eta_100 T

theorem tensor_matrix_rank (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) =
      eta_100 (M := M) ((S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t)) + eta_100 (M := M) ((S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T) := by
  rw [← tensor_inter_kernel, ← weight_eq_map_add_inf_ker]

theorem matrix_map_submodule_ratio (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) ≤ eta_100 (M := M) ((S.map t).sum_bilinear_columns_mul_transpose T) + eta_100 (M := M) ((S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T) := by
  rw [tensor_matrix_rank t]
  exact add_le_add_left (subspace_measure_strict_mono.monotone (map_tensor_le_product_map t S T)) _

variable {T : M.Sub κ}

theorem matrix_image_comparison_of_kernel (t : Matrix ι' ι R) {S : M.Sub ι} (hS : submodule_comparison T S) (hK : submodule_comparison T (S ⊓ exi_108 t ⊥)) :
    eta_100 (M := M) ((S.sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ t)) = eta_100 (M := M) (S.map t) * eta_100 T := by
  have e := tensor_matrix_rank t S T
  rw [hS, hK, weight_eq_map_add_inf_ker t S] at e
  linarith

theorem matrix_map_ratio_of_kernel_comparison (t : Matrix ι' ι R) {S : M.Sub ι} (hS : submodule_comparison T S) (hK : submodule_comparison T (S ⊓ exi_108 t ⊥)) :
    eta_100 (M := M) (S.map t) * eta_100 T ≤ eta_100 (M := M) ((S.map t).sum_bilinear_columns_mul_transpose T) :=
  (matrix_image_comparison_of_kernel t hS hK).ge.trans (subspace_measure_strict_mono.monotone (map_tensor_le_product_map t S T))

theorem submodule_comparison_kernel_image (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : submodule_comparison T n)
    (hK : submodule_comparison T (n ⊓ exi_108 (π * q) ⊥)) (hq : submodule_comparison T (n.map q)) :
    eta_100 (M := M) ((n.map q ⊓ exi_108 π ⊥).sum_bilinear_columns_mul_transpose T) ≤ eta_100 (M := M) (n.map q ⊓ exi_108 π ⊥) * eta_100 T := by
  have image : eta_100 (M := M) (n.map (π * q)) * eta_100 T ≤ eta_100 (M := M) (((n.map q).sum_bilinear_columns_mul_transpose T).map (amplify_matrix κ π)) := by
    rw [← matrix_image_comparison_of_kernel _ hn hK, ← map_amplify_matrix_mul]
    exact subspace_measure_strict_mono.monotone (int_102.Sub.map_monomial_1 _ (map_tensor_le_product_map q n T))
  have e := tensor_matrix_rank π (n.map q) T
  rw [hq, weight_eq_map_add_inf_ker π (n.map q), int_102.Sub.ring_map_comp_compatible] at e
  linarith

theorem submodule_comparison_block_matrix {n : M.Sub ι}
    (hom_polynomial_submodule : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), submodule_comparison T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), submodule_comparison T (n ⊓ exi_108 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : submodule_comparison T ((n ⊓ exi_108 k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (matrix_map_ratio_of_kernel_comparison p (kernels k) (by rw [inf_kernel_from_rows]; exact kernels _))
  have hn : submodule_comparison T n := by simpa using hom_polynomial_submodule (1 : Matrix ι ι R)
  have upper := submodule_comparison_kernel_image (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (hom_polynomial_submodule _)
  rw [map_block_kernel_eq_map_projection, subspace_bound_of_trivial_kernel matrix_submodule_pullback_identity] at upper
  have lower := matrix_map_submodule_ratio (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ exi_108 k ⊥).map p) T
  rw [matrix_submodule_pullback_identity, inf_bot_eq, bot_tensor, bottom_weight_eq_zero, add_zero] at lower
  exact lower.trans upper

end h_arg_10039

end Ari_102.FiniteConfigurations.InvariantSubspace
