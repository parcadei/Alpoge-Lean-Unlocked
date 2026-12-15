import P.ExistsChartForParameterFiber_M53953

namespace w_arith.ExtensionMatrices

open Matrix

namespace number_field_tower_condition

variable {F : Type} [Field F] {m s : ℕ}

lemma nat_add_ne_cast_add_1 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def exists_sum_mul_of_mem_gen (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma sum_row_combination (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, exists_sum_mul_of_mem_gen k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [exists_sum_mul_of_mem_gen, ite_smul, Finset.sum_ite_eq']

lemma row_combination_self (k : Fin m) (c : Fin s → F) : exists_sum_mul_of_mem_gen k c (Fin.castAdd s k) = 1 := by
  simp [exists_sum_mul_of_mem_gen]

lemma det_update_row_add_linear_combination (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← sum_row_combination, det_updateRow_sum, row_combination_self, one_smul]

lemma det_of_row_off_diagonal_zero {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end number_field_tower_condition

open number_field_tower_condition in
theorem number_field_tower_condition_10 : number_field_tower_condition := by
  intro F _ m s k d M c hd height_bihomogeneous_le
  set arithmetic_analytic_parametrization_base_change := Fin.castAdd s k
  set M' := M.updateRow arithmetic_analytic_parametrization_base_change (M arithmetic_analytic_parametrization_base_change + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = arithmetic_analytic_parametrization_base_change
    · subst hr
      have eva_108 : arithmetic_analytic_parametrization_base_change ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, eva_108,
        if_false]
      simp [nat_add_ne_cast_add_1]
    · simp [M', updateRow_ne hr, hd i hi]
  have h_ne_171 : ∀ j, j ≠ arithmetic_analytic_parametrization_base_change → M' arithmetic_analytic_parametrization_base_change j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using height_bihomogeneous_le b
  have h_le_515 : M' arithmetic_analytic_parametrization_base_change arithmetic_analytic_parametrization_base_change = M arithmetic_analytic_parametrization_base_change arithmetic_analytic_parametrization_base_change + ∑ a, c a * M (Fin.natAdd m a) arithmetic_analytic_parametrization_base_change := by
    simp [M', Finset.sum_apply]
  rw [← det_update_row_add_linear_combination k c M, det_of_row_off_diagonal_zero M' arithmetic_analytic_parametrization_base_change h_ne_171, h_le_515]
  set M'' := M'.updateCol arithmetic_analytic_parametrization_base_change (Pi.single arithmetic_analytic_parametrization_base_change 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, arithmetic_analytic_parametrization_base_change, Pi.single_apply, nat_add_ne_cast_add_1]
    · have eva_108 : Fin.castAdd s i ≠ arithmetic_analytic_parametrization_base_change := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne eva_108, hcol i hi, nat_add_ne_cast_add_1]
  have h_loc_5274 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, arithmetic_analytic_parametrization_base_change, Pi.single_apply, hr, diagonal_apply]
    · have eva_108 : Fin.castAdd s i ≠ arithmetic_analytic_parametrization_base_change := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne eva_108, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne eva_108, hcol i hi, diagonal_apply, hr]
  have h_loc_5346 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ arithmetic_analytic_parametrization_base_change := nat_add_ne_cast_add_1 _ _
    have ha : Fin.natAdd m a ≠ arithmetic_analytic_parametrization_base_change := nat_add_ne_cast_add_1 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, h_loc_5274, h_loc_5346, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end w_arith.ExtensionMatrices
