module

public import P.ExistsBoundedCounterexampleCondition_M84136
public import P.MapProductEqSupColumns_M51586
public import P.Core_M38654
import P.SpanInsertOnePowMono_M94065
import P.MemProductIffColumnsRows_M14778

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

section exists_analytic_chart
variable {M : int_102.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem column_image_le_matrix_image (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ exists_independent_test_columns q U :=
  MatrixIntegration_1.column_image_le_matrix_image q U i

theorem test_columns_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ B) : exists_independent_test_columns q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem mem_scalar_family_iff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (homogeneous_gradient_estimate v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  int_102.Sub.mem_scalar_family_iff

theorem arithmetic_action_membership_criterion {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (exists_independent_test_columns q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction_1 M.W q y := by
  classical
  constructor
  · intro hx
    have hle : exists_independent_test_columns q U ≤ (univ.inf fun i => (U i).exi_108 (reindex_matrix ℚ fun _ : Unit => i)).map q := by
      refine test_columns_le fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_scalar_family_iff.1 hx
      refine ⟨Pi.single i y, mem_finset_inf_iff.2 fun j _ => mem_reindex_comap_iff.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [binary_map_apply_eq_sum, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction_1 M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [binary_map_apply_eq_sum, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => column_image_le_matrix_image q U i (mem_scalar_family_iff.2 ⟨y i, hy i, rfl⟩)

theorem mem_swapped_product_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (exists_complementary_rank_minor p K).1 ↔ ∀ k, (fun _ => arithmeticAction_1 M.W p x k) ∈ (K k).1 := by
  simp only [FiniteConfigurations.exists_complementary_rank_minor, mem_finset_inf_iff, mem_univ, true_implies]
  rfl

theorem identity_minor_eq_power [DecidableEq μ] (K : M.Sub Unit) :
    exists_complementary_rank_minor (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  ext_apply_of_mem fun x => by simp only [MatrixSpans.mem_swapped_product_iff, one_matrix_action, aeval_mem_submodule_pow]

theorem identity_matrix_constructions_eq [DecidableEq μ] (U : μ → M.Sub Unit) : exists_independent_test_columns (1 : Matrix μ μ ℚ) U = exists_complementary_rank_minor 1 U :=
  ext_apply_of_mem fun x => by simp [MatrixSpans.arithmetic_action_membership_criterion, MatrixSpans.mem_swapped_product_iff, one_matrix_action]

theorem mul_pow_factorization : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  int_102.Sub.mul_pow_factorization

theorem span_insert_one_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  MatrixIntegration_1.span_insert_one_pow_mono h

theorem gradient_le_pow (v : μ → ℚ) (U : M.Sub Unit) : homogeneous_gradient_estimate v U ≤ pow μ U :=
  MatrixIntegration_1.gradient_le_pow v U

theorem gradient_preserves_join (v : μ → ℚ) (U V : M.Sub Unit) : homogeneous_gradient_estimate v (U ⊔ V) = homogeneous_gradient_estimate v U ⊔ homogeneous_gradient_estimate v V :=
  MatrixIntegration_1.gradient_preserves_join v U V

theorem test_columns_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    exists_independent_test_columns q U ≤ pow μ A :=
  MatrixIntegration_1.test_columns_le_pow q h

theorem test_columns_append_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (Matrix.fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' :=
  MatrixIntegration_1.test_columns_append_eq_sup q q' U U'

theorem complementary_minor_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    exists_complementary_rank_minor (Matrix.fromRows p p') (Sum.elim K K') = exists_complementary_rank_minor p K ⊓ exists_complementary_rank_minor p' K' :=
  ext_apply_of_mem fun x => by
    simp only [MatrixSpans.mem_swapped_product_iff, arithmetic_action_from_rows, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      int_102.Sub.mem_inf_iff_1]

theorem complementary_minor_eq_top_of_empty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : exists_complementary_rank_minor p K = ⊤ := by
  rw [FiniteConfigurations.exists_complementary_rank_minor, Finset.univ_eq_empty, Finset.inf_empty]

theorem test_columns_le_of_span (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    exists_independent_test_columns q U ≤ exists_independent_test_columns q' U' ⊔ pow μ K := by
  refine test_columns_le fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_scalar_family_iff.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((int_102.Sub.map_monomial_1 _ (hc j h0)).trans ?_) (mem_scalar_family_iff.2 ⟨y, hy, rfl⟩)
  exact (int_102.Sub.subspace_correspondence_map_sup _ _ _).le.trans (sup_le_sup (column_image_le_matrix_image q' U' j) (gradient_le_pow _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.exi_108 (reindex_matrix ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.exi_108 (reindex_matrix ℚ fun k => (i, k))

theorem mem_left_iff_columns {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, mem_finset_inf_iff, reindex_matrix_action]
theorem mem_right_iff_rows {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, mem_finset_inf_iff, reindex_matrix_action]

theorem column_product_eq_inf (S : M.Sub ι) (T : M.Sub κ) : S.sum_bilinear_columns_mul_transpose T = left κ S ⊓ right ι T :=
  ext_apply_of_mem fun x => by simp only [InvariantSubspace.mem_product_iff_columns_rows, int_102.Sub.mem_inf_iff_1, mem_left_iff_columns, mem_right_iff_rows]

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
  ext_apply_of_mem fun x => by
    simp only [mem_left_iff_columns, MatrixSpans.mem_swapped_product_iff, kronecker_one_action_apply, Prod.forall]
    exact forall_comm

theorem minor_one_kronecker [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (exists_complementary_rank_minor p K) = exists_complementary_rank_minor ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  ext_apply_of_mem fun x => by simp only [mem_right_iff_rows, MatrixSpans.mem_swapped_product_iff, one_kronecker_action_apply, Prod.forall]

theorem test_columns_kronecker_one [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (exists_independent_test_columns q U) = exists_independent_test_columns (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine ext_apply_of_mem fun x => ?_
  simp only [mem_left_iff_columns, MatrixSpans.arithmetic_action_membership_criterion]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [kronecker_one_action_apply]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => kronecker_one_action_apply q y (m, k)⟩

theorem test_columns_one_kronecker [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (exists_independent_test_columns q U) = exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine ext_apply_of_mem fun x => ?_
  simp only [mem_right_iff_rows, MatrixSpans.arithmetic_action_membership_criterion]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [one_kronecker_action_apply]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => one_kronecker_action_apply q y (i, m)⟩
end exists_analytic_chart

theorem exists_subspace_presentation {M : Fin_101.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : GeneratedSubspace B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = exists_independent_test_columns q U) ∨ ∃ p, S = exists_complementary_rank_minor p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [complementary_minor_inf, ← identity_matrix_constructions_eq, FiniteConfigurations.exists_independent_test_columns, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (homogeneous_gradient_estimate · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact ext_apply_of_mem fun x => by
        simp [MatrixSpans.mem_swapped_product_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, funext_iff]

end Ari_102.FiniteConfigurations.MatrixSpans
