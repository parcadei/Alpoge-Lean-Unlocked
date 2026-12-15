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
  rw [int_102.Sub.sum_bilinear_columns_mul_transpose, inf_val, Submodule.mem_inf, mem_weighted_product_iff]
  refine and_congr Iff.rfl (mem_matrix_preimage_iff.trans (mem_weighted_product_iff.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem bilinear_columns_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.sum_bilinear_columns_mul_transpose T ≤ S'.sum_bilinear_columns_mul_transpose T' :=
  fun _ hx => mem_product_iff_columns_rows.2 ⟨fun k => h ((mem_product_iff_columns_rows.1 hx).1 k), fun i => h' ((mem_product_iff_columns_rows.1 hx).2 i)⟩

theorem bilinear_columns_inf_left (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').sum_bilinear_columns_mul_transpose T = S.sum_bilinear_columns_mul_transpose T ⊓ S'.sum_bilinear_columns_mul_transpose T := by
  ext x
  simp [mem_product_iff_columns_rows, forall_and]
  tauto

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).sum_bilinear_columns_mul_transpose T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((mem_product_iff_columns_rows.1 hx).1 p.2)) p.1

theorem bilinear_columns_prod_comm (S : M.Sub ι) (T : M.Sub κ) : T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 (complexity_select_option K (Equiv.prodComm ι κ)) := by
  ext x
  rw [mem_selection_preimage_iff, mem_product_iff_columns_rows, mem_product_iff_columns_rows]
  exact And.comm

theorem bilinear_columns_prod_comm_le_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.sum_bilinear_columns_mul_transpose S ≤ B.exi_108 (complexity_select_option K (Equiv.prodComm ι κ)) ↔ S.sum_bilinear_columns_mul_transpose T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (bilinear_columns_prod_comm S T).trans_le (monotone_setoid_comap _ h)⟩
  have := mem_selection_preimage_iff.1 (h (show x ∘ Prod.swap ∈ (T.sum_bilinear_columns_mul_transpose S).1 from mem_product_iff_columns_rows.2 (mem_product_iff_columns_rows.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem arithmetic_action_kronecker_apply (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction_1 M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction_1 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction_1 M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction_1 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem map_tensor_le_product_map (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ t') ≤ (S.map t).sum_bilinear_columns_mul_transpose (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := mem_product_iff_columns_rows.1 hx
  refine mem_product_iff_columns_rows.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [arithmetic_action_kronecker_apply]
    exact variable_pow_eq_sum_iff_map.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [kronecker_action_row]
    exact variable_pow_eq_sum_iff_map.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem tensor_product_bound_le (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.exi_108 t).sum_bilinear_columns_mul_transpose (T.exi_108 t') ≤ (S.sum_bilinear_columns_mul_transpose T).exi_108 (t ⊗ₖ t') :=
  map_le_iff_le_comap_2.1 <| (map_tensor_le_product_map _ _ t t').trans <|
    bilinear_columns_mono ((map_comap_galois_connection t).l_u_le S) ((map_comap_galois_connection t').l_u_le T)

theorem tensor_inter_kernel [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.sum_bilinear_columns_mul_transpose T ⊓ exi_108 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ exi_108 t ⊥).sum_bilinear_columns_mul_transpose T := by
  ext x
  have hcol : ∀ k, arithmeticAction_1 M.W t (fun i => x (i, k)) = fun i' => arithmeticAction_1 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [arithmetic_action_kronecker_apply, Matrix.one_apply]
  simp only [inf_val, Submodule.mem_inf, mem_product_iff_columns_rows, mem_matrix_preimage_iff, bot_val, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem bilinear_columns_kronecker_kernel [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.sum_bilinear_columns_mul_transpose T ⊓ exi_108 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.sum_bilinear_columns_mul_transpose (T ⊓ exi_108 t ⊥) := by
  ext x
  have height_bihomogeneous_le : ∀ i, arithmeticAction_1 M.W t (fun k => x (i, k)) = fun k' => arithmeticAction_1 M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [kronecker_action_row, Matrix.one_apply]
  simp only [inf_val, Submodule.mem_inf, mem_product_iff_columns_rows, mem_matrix_preimage_iff, bot_val, Submodule.mem_bot, height_bihomogeneous_le,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def subobject_family_relation_1 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), int_102.GeneratedSublattice 𝒰 ι S → int_102.GeneratedSublattice 𝒰' κ T →
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = eta_100 S * eta_100 T

namespace subobject_family_relation_1
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : subobject_family_relation_1 𝒰 𝒰')
include h

theorem symm : subobject_family_relation_1 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [bilinear_columns_prod_comm T S, subspace_reindex_of_indicator, h T S hT hS, mul_comm]

theorem map_kronecker_one [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).sum_bilinear_columns_mul_transpose T := by
  refine eq_of_le_of_rank_ge ((map_tensor_le_product_map S T t 1).trans_eq (by simp)) ?_
  have e₁ := weight_eq_map_add_inf_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.sum_bilinear_columns_mul_transpose T)
  rw [tensor_inter_kernel, h S T hS hT, h _ T (hS.inf ((int_102.GeneratedSublattice.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - eta_100 T * weight_eq_map_add_inf_ker t S

theorem bilinear_columns_map_kronecker [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.sum_bilinear_columns_mul_transpose T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.sum_bilinear_columns_mul_transpose (T.map t) := by
  refine eq_of_le_of_rank_ge ((map_tensor_le_product_map S T 1 t).trans_eq (by simp)) ?_
  have e₁ := weight_eq_map_add_inf_ker ((1 : Matrix ι ι K) ⊗ₖ t) (S.sum_bilinear_columns_mul_transpose T)
  rw [bilinear_columns_kronecker_kernel, h S T hS hT, h S _ hS (hT.inf ((int_102.GeneratedSublattice.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - eta_100 S * weight_eq_map_add_inf_ker t T

theorem map_kronecker_eq_product_of_maps {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hT : int_102.GeneratedSublattice 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.sum_bilinear_columns_mul_transpose T).map (t ⊗ₖ t') = (S.map t).sum_bilinear_columns_mul_transpose (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← ring_map_comp_compatible,
    h.bilinear_columns_map_kronecker hS hT, h.map_kronecker_one hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem bilinear_columns_sup_left {S S' : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice 𝒰 ι S) (hS' : int_102.GeneratedSublattice 𝒰 ι S')
    (hT : int_102.GeneratedSublattice 𝒰' κ T) : (S ⊔ S').sum_bilinear_columns_mul_transpose T = S.sum_bilinear_columns_mul_transpose T ⊔ S'.sum_bilinear_columns_mul_transpose T := by
  refine (eq_of_le_of_rank_ge (sup_le (bilinear_columns_mono le_sup_left le_rfl) (bilinear_columns_mono le_sup_right le_rfl)) ?_).symm
  have e₁ := weight_sup_add_weight_inf (S.sum_bilinear_columns_mul_transpose T) (S'.sum_bilinear_columns_mul_transpose T)
  rw [← bilinear_columns_inf_left, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination eta_100 T * weight_sup_add_weight_inf S S' - e₁

theorem bilinear_columns_isup_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, int_102.GeneratedSublattice 𝒰 ι (S j))
    (hT : int_102.GeneratedSublattice 𝒰' κ T) : int_102.Sub.sum_bilinear_columns_mul_transpose (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).sum_bilinear_columns_mul_transpose T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).sum_bilinear_columns_mul_transpose T ≤ s.sup fun j => (S j).sum_bilinear_columns_mul_transpose T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot_tensor]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.bilinear_columns_sup_left (hS j) (.integral_hypotheses_finite_union s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem bilinear_columns_le_of_pairwise_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, int_102.GeneratedSublattice 𝒰 ι (S j)) (hT : ∀ j, int_102.GeneratedSublattice 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).sum_bilinear_columns_mul_transpose (T j') ≤ B) : int_102.Sub.sum_bilinear_columns_mul_transpose (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : int_102.GeneratedSublattice 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .integral_hypotheses_finite_union _ fun j _ => hT j
  refine (h.bilinear_columns_isup_le hS hT').trans (iSup_le fun j => bilinear_columns_prod_comm_le_iff.1 ?_)
  exact (h.symm.bilinear_columns_isup_le hT (hS j)).trans (iSup_le fun j' => bilinear_columns_prod_comm_le_iff.2 (hB j j'))
end subobject_family_relation_1

end PolynomialMatrixFamilies
end weighted_atlas_transform
end Ari_102
