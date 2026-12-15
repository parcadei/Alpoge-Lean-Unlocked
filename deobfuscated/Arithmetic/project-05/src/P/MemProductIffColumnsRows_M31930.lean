module

public import P.ProjectiveImageCriterion_M17294
import P.SubspaceBoundOfTrivialKernel_M18360
import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixFamilies
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_product_iff_columns_rows {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans (mem_weighted_product_iff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_action_eq_reindex Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem bilinear_columns_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.sum_bilinear_columns_mul_transpose T ≤ S'.sum_bilinear_columns_mul_transpose T' :=
  fun _ hx => mem_product_iff_columns_rows.2 ⟨fun k => h ((mem_product_iff_columns_rows.1 hx).1 k), fun i => h' ((mem_product_iff_columns_rows.1 hx).2 i)⟩

theorem bilinear_columns_inf_left (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').sum_bilinear_columns_mul_transpose T = S.sum_bilinear_columns_mul_transpose T ⊓ S'.sum_bilinear_columns_mul_transpose T := ext_apply_of_mem fun x => by
  simp only [mem_product_iff_columns_rows, mem_inf_iff_1, forall_and]
  tauto

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).sum_bilinear_columns_mul_transpose T = ⊥ := bot_unique fun _ hx =>
  mem_bot_of_empty_variables.2 (funext fun p => congrFun (mem_bot_of_empty_variables.1 ((mem_product_iff_columns_rows.1 hx).1 p.2)) p.1)

theorem bilinear_columns_prod_comm (S : M.Sub ι) (T : M.Sub κ) : T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 (complexity_select_option K (Equiv.prodComm ι κ)) :=
  ext_apply_of_mem fun x => by
    rw [mem_selection_preimage_iff, mem_product_iff_columns_rows, mem_product_iff_columns_rows]
    exact and_comm

theorem bilinear_columns_prod_comm_le_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.sum_bilinear_columns_mul_transpose S ≤ B.exi_108 (complexity_select_option K (Equiv.prodComm ι κ)) ↔ S.sum_bilinear_columns_mul_transpose T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (bilinear_columns_prod_comm S T).trans_le (monotone_setoid_comap _ h)⟩
  exact mem_selection_preimage_iff (x := fun p => x p.swap).1 (h (mem_product_iff_columns_rows.2 (mem_product_iff_columns_rows.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem arithmetic_action_kronecker_apply (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction_1 M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction_1 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction_1 M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction_1 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem map_tensor_le_product_map (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ t') ≤ (S.map t).sum_bilinear_columns_mul_transpose (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_product_iff_columns_rows.1 hx
  refine mem_product_iff_columns_rows.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (arithmetic_action_kronecker_apply t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (kronecker_action_row t t' x i').symm⟩

theorem tensor_product_bound_le (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.exi_108 t).sum_bilinear_columns_mul_transpose (T.exi_108 t') ≤ (S.sum_bilinear_columns_mul_transpose T).exi_108 (t ⊗ₖ t') :=
  map_le_iff_le_comap_2.1 ((map_tensor_le_product_map _ _ t t').trans (bilinear_columns_mono (map_le_iff_le_comap_2.2 le_rfl) (map_le_iff_le_comap_2.2 le_rfl)))

theorem tensor_inter_kernel [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.sum_bilinear_columns_mul_transpose T ⊓ exi_108 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => arithmeticAction_1 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      arithmeticAction_1 M.W t fun i => x (i, k) := fun x k => by
    simp [arithmetic_action_kronecker_apply, Matrix.one_apply]
  refine ext_apply_of_mem fun x => ?_
  simp only [mem_inf_iff_1, mem_product_iff_columns_rows, mem_matrix_preimage_iff, mem_bot_of_empty_variables, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def subobject_family_relation_1 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), int_102.GeneratedSublattice 𝒰 ι S → int_102.GeneratedSublattice 𝒰' κ T →
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = eta_100 S * eta_100 T

namespace subobject_family_relation_1
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : subobject_family_relation_1 𝒰 𝒰')
include h

theorem symm : subobject_family_relation_1 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [bilinear_columns_prod_comm, subspace_reindex_of_indicator, h S T hS hT, mul_comm]

theorem map_kronecker_one [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).sum_bilinear_columns_mul_transpose T := by
  refine eq_of_le_of_rank_ge ((map_tensor_le_product_map S T t 1).trans_eq (by rw [int_102.Sub.map_one_1])) (le_of_eq ?_)
  have exists_int_of_linear_tests := weight_eq_map_add_inf_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.sum_bilinear_columns_mul_transpose T)
  rw [tensor_inter_kernel, h _ _ hS hT, h _ _ (hS.inf ((int_102.GeneratedSublattice.bot _).comap t)) hT, weight_eq_map_add_inf_ker t S] at exists_int_of_linear_tests
  rw [h _ _ (hS.map t) hT]
  linarith

theorem bilinear_columns_map_kronecker [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.sum_bilinear_columns_mul_transpose T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.sum_bilinear_columns_mul_transpose (T.map t) := by
  refine le_antisymm ((map_tensor_le_product_map S T 1 t).trans_eq (by rw [int_102.Sub.map_one_1])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.map_kronecker_one hT hS t).ge
    (mem_product_iff_columns_rows (x := fun p => y p.swap).2 (mem_product_iff_columns_rows.1 hy).symm)
  refine ⟨fun p => x p.swap, mem_product_iff_columns_rows.2 (mem_product_iff_columns_rows.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem map_kronecker_eq_product_of_maps {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ t') = (S.map t).sum_bilinear_columns_mul_transpose (T.map t') := by
  classical
  rw [← h.bilinear_columns_map_kronecker (hS.map t) hT, ← h.map_kronecker_one hS hT, ring_map_comp_compatible, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem bilinear_columns_sup_left {S S' : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hS' : int_102.GeneratedSublattice 𝒰 ι S')
    (hT : int_102.GeneratedSublattice 𝒰' κ T) : (S ⊔ S').sum_bilinear_columns_mul_transpose T = S.sum_bilinear_columns_mul_transpose T ⊔ S'.sum_bilinear_columns_mul_transpose T := by
  refine (eq_of_le_of_rank_ge (sup_le (bilinear_columns_mono le_sup_left le_rfl) (bilinear_columns_mono le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have complex_base_fiber_tuple_term := weight_sup_add_weight_inf (M := M) (S.sum_bilinear_columns_mul_transpose T) (S'.sum_bilinear_columns_mul_transpose T)
  rw [← bilinear_columns_inf_left, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at complex_base_fiber_tuple_term
  rw [h _ _ (hS.sup hS') hT]
  linear_combination eta_100 T * weight_sup_add_weight_inf S S' - complex_base_fiber_tuple_term

theorem bilinear_columns_isup_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, int_102.GeneratedSublattice 𝒰 ι (S j))
    (hT : int_102.GeneratedSublattice 𝒰' κ T) : int_102.Sub.sum_bilinear_columns_mul_transpose (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).sum_bilinear_columns_mul_transpose T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (bot_tensor T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.bilinear_columns_sup_left (hS j) (int_102.GeneratedSublattice.integral_hypotheses_finite_union s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem bilinear_columns_le_of_pairwise_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, int_102.GeneratedSublattice 𝒰 ι (S j)) (hT : ∀ j, int_102.GeneratedSublattice 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).sum_bilinear_columns_mul_transpose (T j') ≤ B) : int_102.Sub.sum_bilinear_columns_mul_transpose (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : int_102.GeneratedSublattice 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ int_102.GeneratedSublattice.integral_hypotheses_finite_union _ fun j _ => hT j
  refine (h.bilinear_columns_isup_le hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact bilinear_columns_prod_comm_le_iff.1 ((h.symm.bilinear_columns_isup_le hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => bilinear_columns_prod_comm_le_iff.2 (hB j j')))
end subobject_family_relation_1

end PolynomialMatrixFamilies
end weighted_atlas_transform
end Ari_102
