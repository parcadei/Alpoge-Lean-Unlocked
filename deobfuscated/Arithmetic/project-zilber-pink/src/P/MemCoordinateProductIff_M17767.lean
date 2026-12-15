module
public import P.SubspaceDegree_M33392

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace HasComplexityBound
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem subobject_ext {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := int_102.Sub.ext h

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → A.M.W) : Ari_102.arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [binary_map_apply_eq_sum, reindexing_matrix, ← Equiv.eq_symm_apply]

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) : Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → A.M.W) : Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]

theorem mem_bot_of_empty_variables {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_sum_submodule_iff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (is_big_o_finset_sum S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [permutation_matrix_action]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [permutation_matrix_action, Function.comp_def] using hy

theorem mem_right_pullback_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [int_102.Sub.mem_matrix_preimage_iff, right_inclusion_matrix_action]

theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [projection_action_eq_comp_inl (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, projection_action_eq_comp_inl (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem mem_iinf_iff {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toint_102.finite_iinf_mem fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, mem_iinf_iff]; refine forall_congr' fun j => ?_
  change Ari_102.arithmeticAction_1 A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [arithmeticAction_1]

theorem mem_product_iff_columns {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (weighted_product_bound_2 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := int_102.Sub.mem_weighted_product_iff

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem reindex_refl_1 : exists_perm_iff_constant_on_classes (Equiv.refl ι) S = S := subobject_ext fun x => by rw [mem_reindex_iff]; rfl

theorem reindex_submodule_comp (e : ι ≃ κ) (f : κ ≃ μ) : exists_perm_iff_constant_on_classes (e.trans f) S = exists_perm_iff_constant_on_classes f (exists_perm_iff_constant_on_classes e S) := subobject_ext fun x => by rw [mem_reindex_iff, mem_reindex_iff, mem_reindex_iff]; rfl

theorem reindex_symm_of_eq {e : ι ≃ κ} (h : exists_perm_iff_constant_on_classes e S = T) : exists_perm_iff_constant_on_classes e.symm T = S := by
  subst h
  exact subobject_ext fun x => by
    rw [mem_reindex_iff, mem_reindex_iff, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem reindex_direct_sum {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    exists_perm_iff_constant_on_classes (e.sumCongr f) (is_big_o_finset_sum S T) = is_big_o_finset_sum (exists_perm_iff_constant_on_classes e S) (exists_perm_iff_constant_on_classes f T) := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_reindex_iff, mem_reindex_iff]
  rfl

theorem direct_sum_reindex_swap : exists_perm_iff_constant_on_classes (Equiv.sumComm ι κ) (is_big_o_finset_sum S T) = is_big_o_finset_sum T S := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]
  exact and_comm

theorem finset_sum_assoc : exists_perm_iff_constant_on_classes (Equiv.sumAssoc ι κ μ) (is_big_o_finset_sum (is_big_o_finset_sum S T) V) = is_big_o_finset_sum S (is_big_o_finset_sum T V) := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, and_assoc]
  rfl

def sum_swap_left_equiv (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem direct_sum_left_comm : exists_perm_iff_constant_on_classes (sum_swap_left_equiv ι κ μ) (is_big_o_finset_sum S (is_big_o_finset_sum T V)) = is_big_o_finset_sum T (is_big_o_finset_sum S V) := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]
  exact and_left_comm

theorem reindex_sum_empty [IsEmpty κ] : exists_perm_iff_constant_on_classes (Equiv.sumEmpty ι κ) (is_big_o_finset_sum S T) = S := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem sub_eq_of_is_empty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := subobject_ext fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem weighted_transform_derivative_congr (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (Sum.elim U U') = is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U') := subobject_ext fun x => by
  rw [mem_coordinate_product_iff, mem_sum_submodule_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]
  rfl

theorem weighted_sum_reindex (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : exists_perm_iff_constant_on_classes e (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e.symm) := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_coordinate_product_iff, mem_coordinate_product_iff]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem submodule_sum_unit (U : A.M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (fun _ : Unit => U) = U := subobject_ext fun x => by
  rw [mem_coordinate_product_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem submodule_sum_bot : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := subobject_ext fun x => by
  rw [mem_coordinate_product_iff, mem_bot_of_empty_variables]
  exact ⟨fun h => funext fun i => congrFun (mem_bot_of_empty_variables.1 (h i)) (), by rintro rfl j; exact mem_bot_of_empty_variables.2 rfl⟩

def sum_prod_fin_succ_equiv_1 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem weighted_product_successor_recursion (n : ℕ) : exists_perm_iff_constant_on_classes (sum_prod_fin_succ_equiv_1 ι n) (is_big_o_finset_sum S (weighted_product_bound_2 n S)) = weighted_product_bound_2 (n + 1) S := subobject_ext fun x => by
  rw [mem_reindex_iff, mem_sum_submodule_iff, mem_product_iff_columns, mem_product_iff_columns, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem exists_pairing_cone_of_dual_family : flat (exists_perm_iff_constant_on_classes (Equiv.sumSumSumComm ι κ μ ν) (is_big_o_finset_sum Q (is_big_o_finset_sum V T'))) = is_big_o_finset_sum (flat Q) T' := subobject_ext fun x => by
  rw [mem_right_pullback_iff, mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_right_pullback_iff]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem direct_sum_height_bound : height_bound_of_log_estimate (exists_perm_iff_constant_on_classes (Equiv.sumSumSumComm ι κ μ ν) (is_big_o_finset_sum Q (is_big_o_finset_sum V T'))) = is_big_o_finset_sum (height_bound_of_log_estimate Q) V := subobject_ext fun x => by
  rw [mem_left_projection_iff, mem_sum_submodule_iff, mem_left_projection_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, wed_100⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact wed_100
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem projection_matrix_reindex_interchange : left_projection_matrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (left_projection_matrix ι κ) 0 0 (left_projection_matrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [left_projection_matrix, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem left_projection_mul_from_rows [DecidableEq ι] (t : Matrix κ ι ℤ) :
    left_projection_matrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, left_projection_matrix, Matrix.fromRows_apply_inl]

end HasComplexityBound
end DenseRationalPlaceSystem
end Ari_102
