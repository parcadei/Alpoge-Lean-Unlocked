module

public import P.ExistsBoundedCounterexampleCondition_M84136
public import P.Core_M38654

@[expose] public section

open Finset Matrix
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub
variable {M : int_102.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_swapped_product_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (exists_complementary_rank_minor p K).1 ↔ ∀ k, (fun _ => arithmeticAction_1 M.W p x k) ∈ (K k).1 := by
  simp only [exists_complementary_rank_minor, mem_finset_inf_iff, mem_univ, forall_true_left]
  rfl

theorem complementary_minor_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    exists_complementary_rank_minor (fromRows p p') (Sum.elim K K') = exists_complementary_rank_minor p K ⊓ exists_complementary_rank_minor p' K' :=
  ext_apply_of_mem fun x => by simp only [mem_swapped_product_iff, Sub.mem_inf_iff_1, arithmetic_action_from_rows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem complementary_minor_sum_submodule (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    exists_complementary_rank_minor (fromBlocks p 0 0 p') (Sum.elim K K') = (exists_complementary_rank_minor p K).sum_index_submodule (exists_complementary_rank_minor p' K') :=
  ext_apply_of_mem fun x => by
    simp only [mem_swapped_product_iff, mem_sum_index_submodule_iff, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem complementary_minor_eq_top_of_empty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : exists_complementary_rank_minor p K = ⊤ := by simp [exists_complementary_rank_minor]

theorem complementary_minor_submatrix_prod (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').exi_108 m = exists_complementary_rank_minor (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  ext_apply_of_mem fun x => by
    simp only [mem_swapped_product_iff, mem_matrix_preimage_iff, Sub.aeval_mem_submodule_pow, mem_finset_inf_iff, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem rank_minor_ones_eq_inf (K : κ → M.Sub Unit) : exists_complementary_rank_minor (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (exi_108 · (K k)) this).trans (comap_valuation_eq_one_iff_3 _)

theorem test_columns_one_eq_sup (U : ι → M.Sub Unit) : exists_independent_test_columns (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.map_one_1 _)

theorem test_columns_map_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (exists_independent_test_columns q U).map p = exists_independent_test_columns (p * q) U := by
  unfold exists_independent_test_columns
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.subspace_correspondence_map_sup p) (Sub.map_bot_1 p)]
  exact sup_congr rfl fun i _ => Sub.ring_map_comp_compatible p _ (U i)

theorem test_columns_append_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' := by
  unfold exists_independent_test_columns
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem test_columns_sum_submodule (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (fromBlocks q 0 0 q') (Sum.elim U U') = (exists_independent_test_columns q U).sum_index_submodule (exists_independent_test_columns q' U') := by
  classical
  have h := map_sum_index_from_cols (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (exists_independent_test_columns q U) (exists_independent_test_columns q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one_1, test_columns_map_mul, test_columns_map_mul] at h
  rw [h, ← test_columns_append_eq_sup, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem matrix_map_sup_formula {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).exi_108 t =
      (X.sum_index_submodule X' ⊓ (L.pow κ).exi_108 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h_loc_24011 : ∀ {l}, l ∈ (L.pow ι).1 → arithmeticAction_1 M.W t l ∈ (L.pow κ).1 := fun hl => map_pow_le_pow_1 t L ⟨_, hl, rfl⟩
  refine ext_apply_of_mem fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 (mem_matrix_preimage_iff.1 h')
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_matrix_preimage_iff.2 ?_⟩, rfl⟩, l, hl, by simp [arithmetic_action_from_cols]⟩
    have : arithmeticAction_1 M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - arithmeticAction_1 M.W t l := by
      rw [map_add] at e
      simp only [arithmetic_action_from_cols, matrix_mul_action_eq_comp_apply, arithmetic_action_neg_1, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h_loc_24011 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 h
    obtain ⟨hy, hy'⟩ := mem_sum_index_submodule_iff.1 hz₀
    refine ⟨mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [arithmetic_action_from_cols]⟩, mem_matrix_preimage_iff.2 <|
      mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_matrix_preimage_iff.1 hz) (h_loc_24011 hl), ?_⟩⟩
    simp only [arithmetic_action_from_cols, matrix_mul_action_eq_comp_apply, arithmetic_action_neg_1, zero_matrix_action, map_add, add_zero]
    abel

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
