module

public import P.ExistsBoundedCounterexampleCondition_M84136
public import P.MapProductEqSupColumns_M51586
public import P.Core_M38654

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

section exists_analytic_chart
variable {M : int_102.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem column_image_le_matrix_image (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ exists_independent_test_columns q U :=
  Finset.le_sup (f := fun i => homogeneous_gradient_estimate (fun m => q m i) (U i)) (mem_univ i)

theorem test_columns_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ B) : exists_independent_test_columns q U ≤ B := Finset.sup_le fun i _ => h i

theorem mem_scalar_family_iff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (homogeneous_gradient_estimate v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem arithmetic_action_membership_criterion {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (exists_independent_test_columns q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction_1 M.W q y := by
  classical
  constructor
  · have h : exists_independent_test_columns q U ≤ (univ.inf fun i => (U i).exi_108 (reindex_matrix ℚ fun _ : Unit => i)).map q := by
      refine test_columns_le fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_scalar_family_iff.1 hx
      refine ⟨Pi.single i y, mem_finset_inf_iff.2 fun j _ => ?_, ?_⟩
      · rw [mem_matrix_preimage_iff, reindex_matrix_action]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [binary_map_apply_eq_sum, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := mem_finset_inf_iff.1 hy i (mem_univ i)
    rwa [mem_matrix_preimage_iff, reindex_matrix_action] at this
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction_1 M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [binary_map_apply_eq_sum]
    rw [this]
    exact (exists_independent_test_columns q U).1.sum_mem fun i _ => column_image_le_matrix_image q U i (mem_scalar_family_iff.2 ⟨_, hy i, rfl⟩)

theorem mem_swapped_product_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (exists_complementary_rank_minor p K).1 ↔ ∀ k, (fun _ => arithmeticAction_1 M.W p x k) ∈ (K k).1 := by
  simp only [exists_complementary_rank_minor, mem_finset_inf_iff, mem_univ, forall_true_left]
  rfl

theorem identity_minor_eq_power [DecidableEq μ] (K : M.Sub Unit) : exists_complementary_rank_minor (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  ext_apply_of_mem fun x => by simp only [mem_swapped_product_iff, one_matrix_action, aeval_mem_submodule_pow]

theorem identity_matrix_constructions_eq [DecidableEq μ] (U : μ → M.Sub Unit) : exists_independent_test_columns (1 : Matrix μ μ ℚ) U = exists_complementary_rank_minor 1 U :=
  ext_apply_of_mem fun x => by
    simp only [mem_swapped_product_iff, arithmetic_action_membership_criterion, one_matrix_action]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem mul_pow_factorization : pow μ (⊤ : M.Sub Unit) = ⊤ := ext_apply_of_mem fun x => by simp only [aeval_mem_submodule_pow, subfield_condition_top, implies_true]

theorem span_insert_one_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => aeval_mem_submodule_pow.2 fun i => h (aeval_mem_submodule_pow.1 hx i)

theorem gradient_le_pow (v : μ → ℚ) (U : M.Sub Unit) : homogeneous_gradient_estimate v U ≤ pow μ U := by
  have h := map_pow_le_pow_1 (fun i (_ : Unit) => v i) U
  rwa [pow_unit_1] at h

theorem gradient_preserves_join (v : μ → ℚ) (U V : M.Sub Unit) : homogeneous_gradient_estimate v (U ⊔ V) = homogeneous_gradient_estimate v U ⊔ homogeneous_gradient_estimate v V := int_102.Sub.subspace_correspondence_map_sup _ U V

theorem test_columns_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    exists_independent_test_columns q U ≤ pow μ A := test_columns_le fun i => (gradient_le_pow _ _).trans (span_insert_one_pow_mono (h i))

theorem test_columns_append_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (Matrix.fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' := by
  refine le_antisymm (test_columns_le ?_) (sup_le (test_columns_le fun i => ?_) (test_columns_le fun i => ?_))
  · rintro (i | i)
    exacts [(column_image_le_matrix_image q U i).trans le_sup_left, (column_image_le_matrix_image q' U' i).trans le_sup_right]
  · exact column_image_le_matrix_image (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact column_image_le_matrix_image (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem complementary_minor_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    exists_complementary_rank_minor (Matrix.fromRows p p') (Sum.elim K K') = exists_complementary_rank_minor p K ⊓ exists_complementary_rank_minor p' K' :=
  ext_apply_of_mem fun x => by simp only [mem_swapped_product_iff, mem_inf_iff_1, arithmetic_action_from_rows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem complementary_minor_eq_top_of_empty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : exists_complementary_rank_minor p K = ⊤ :=
  ext_apply_of_mem fun x => by simp only [mem_swapped_product_iff, subfield_condition_top, IsEmpty.forall_iff]

theorem test_columns_le_of_span (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    exists_independent_test_columns q U ≤ exists_independent_test_columns q' U' ⊔ pow μ K := by
  classical
  refine test_columns_le fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_scalar_family_iff.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : homogeneous_gradient_estimate (fun m => q' m j) (U i) ≤ exists_independent_test_columns q' U' ⊔ pow μ K :=
    (map_monomial_1 _ (hU j hj)).trans ((int_102.Sub.subspace_correspondence_map_sup _ _ _).le.trans (sup_le_sup (column_image_le_matrix_image q' U' j) (gradient_le_pow _ K)))
  exact h₁ (mem_scalar_family_iff.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.exi_108 (reindex_matrix ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.exi_108 (reindex_matrix ℚ fun k => (i, k))

theorem mem_left_iff_columns {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, mem_finset_inf_iff, mem_univ, forall_true_left, mem_matrix_preimage_iff, reindex_matrix_action]
theorem mem_right_iff_rows {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, mem_finset_inf_iff, mem_univ, forall_true_left, mem_matrix_preimage_iff, reindex_matrix_action]

theorem column_product_eq_inf (S : M.Sub ι) (T : M.Sub κ) : S.sum_bilinear_columns_mul_transpose T = left κ S ⊓ right ι T := by
  refine ext_apply_of_mem fun x => ?_
  rw [mem_inf_iff_1, mem_left_iff_columns, mem_right_iff_rows]
  refine and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans (mem_weighted_product_iff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_action_eq_reindex Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem kronecker_one_action_apply [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    arithmeticAction_1 M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = arithmeticAction_1 M.W t (fun i => x (i, p.2)) p.1 := by
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem one_kronecker_action_apply [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    arithmeticAction_1 M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = arithmeticAction_1 M.W t (fun k => x (p.1, k)) p.2 := by
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

theorem minor_kronecker_one [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (exists_complementary_rank_minor p K) = exists_complementary_rank_minor (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  ext_apply_of_mem fun x => by simp only [mem_left_iff_columns, mem_swapped_product_iff, kronecker_one_action_apply, Prod.forall]; exact forall_comm

theorem minor_one_kronecker [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (exists_complementary_rank_minor p K) = exists_complementary_rank_minor ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  ext_apply_of_mem fun x => by simp only [mem_right_iff_rows, mem_swapped_product_iff, one_kronecker_action_apply, Prod.forall]

theorem test_columns_kronecker_one [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (exists_independent_test_columns q U) = exists_independent_test_columns (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine ext_apply_of_mem fun x => ?_
  simp only [mem_left_iff_columns, arithmetic_action_membership_criterion]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [kronecker_one_action_apply, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => kronecker_one_action_apply q y (i, k)⟩

theorem test_columns_one_kronecker [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (exists_independent_test_columns q U) = exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine ext_apply_of_mem fun x => ?_
  simp only [mem_right_iff_rows, arithmetic_action_membership_criterion]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [one_kronecker_action_apply, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => one_kronecker_action_apply q y (k, i)⟩
end exists_analytic_chart

theorem exists_subspace_presentation {M : Fin_101.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : GeneratedSubspace B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = exists_independent_test_columns q U) ∨ ∃ p, S = exists_complementary_rank_minor p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [complementary_minor_inf, ← identity_matrix_constructions_eq]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, exists_independent_test_columns]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact ext_apply_of_mem fun x => by simp only [mem_swapped_product_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, funext_iff, Pi.zero_apply, forall_const]

end Ari_102.FiniteConfigurations.MatrixSpans
