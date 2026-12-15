module

public import P.OrderedFamilyIso_M16208
public import P.ExistsPermIffConstantOnClasses_M66127

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace FiniteCoordinateOrbit
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev block_matrix (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem block_action_apply (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_matrix n t)) x (k, j) = arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) (fun i => x (i, j)) k := by
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem weighted_product_bound_map (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (block_matrix n t) (weighted_product_bound_2 n S) = weighted_product_bound_2 n (prime_degree_bounds_map_cast_int_matrix t S) :=
  subobject_ext fun x => by
    simp only [variable_pow_eq_sum_iff_map, mem_weighted_product_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (block_action_apply n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [block_action_apply]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem block_matrix_mul_vec_injective (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (block_matrix n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem block_matrix_log_entry_le (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : block_matrix n t p q ≠ 0) : Real.log |(block_matrix n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem integer_height_block_matrix (n : ℕ) (t : Matrix κ ι ℤ) : integer_matrix_height (block_matrix n t) = n * integer_matrix_height t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => block_matrix n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold integer_matrix_height
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem matrix_subspace_measure_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t' (exists_perm_iff_constant_on_classes e S) = A.matrix_subspace_measure t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, matrix_subspace_measure, local_matrix_error_reindex]

theorem matrix_measure_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.matrix_subspace_measure (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.matrix_subspace_measure t S + A.matrix_subspace_measure t' S' := by
  simp only [matrix_subspace_measure, local_matrix_error_block_add, mul_add, ENNReal.tsum_add]

theorem block_subspace_measure_eq_mul (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (block_matrix n t) (weighted_product_bound_2 n S) = n * A.matrix_subspace_measure t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.local_matrix_error ℓ (block_matrix 0 t) (weighted_product_bound_2 0 S) = 0 :=
      matrix_defect_eq_zero_of_left_inverse ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [matrix_subspace_measure, h]
  | succ n ih =>
    have h := matrix_subspace_measure_reindex (sum_prod_fin_succ_equiv ι n) (sum_prod_fin_succ_equiv κ n) (t := Matrix.fromBlocks t 0 0 (block_matrix n t))
      (t' := block_matrix (n + 1) t) ?_ (is_big_o_finset_sum S (weighted_product_bound_2 n S))
    · rw [weighted_product_fin_succ fun _ => S, matrix_measure_block_diagonal, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [sum_prod_fin_succ_equiv, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem generated_sublattice_weighted_product (n : ℕ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (weighted_product_bound_2 n S) := generated_sublattice_weighted_product_1 fun _ => h

theorem OrderedFamilyIso.scale_condition_transfer {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') {α s : ℝ} (hs : A.submodule_scale_condition S α s) :
    A.submodule_scale_condition S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.exists_perm_iff_constant_on_classes e

theorem repeated_space_scale_condition {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.submodule_scale_condition (weighted_product_bound_2 n (prime_degree_bounds_map_cast_int_matrix g S)) (α - r) s) :
    A.submodule_scale_condition (weighted_product_bound_2 n S) α (s + n * A.local_component_lifting g S - n * integer_matrix_height g) := by
  rw [← weighted_product_bound_map] at h
  have := submodule_scale_condition.residue_basis_lifts_of_injective_matrix (α := α) (block_matrix_mul_vec_injective n hg) (fun p q hpq => (block_matrix_log_entry_le n hr p q hpq).trans (by simp)) h
  rwa [block_subspace_measure_eq_mul, integer_height_block_matrix, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← local_component_eq_to_real (matrix_index_ne_top g hS)] at this

def replicated_subobject (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ (Fin n)) (weighted_product_bound_2 n S)

theorem ordered_family_iso_iterate (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : OrderedFamilyIso (weighted_product_bound_2 n S) (replicated_subobject n S) := ⟨_, rfl⟩

theorem generated_sublattice_iterate (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (replicated_subobject n S) :=
  generated_sublattice_map_2 _ (generated_sublattice_weighted_product n h)

theorem mem_block_space_iff_columns_mem (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (replicated_subobject n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [replicated_subobject, mem_reindex_iff, mem_weighted_product_iff]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flat_of_repeated_subspace (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (replicated_subobject n S) = weighted_product_bound_2 n (flat S) :=
  subobject_ext fun x => by simp only [mem_right_pullback_iff, mem_block_space_iff_columns_mem, mem_weighted_product_iff]

theorem height_of_repeated_subspace (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : height_bound_of_log_estimate (replicated_subobject n S) = weighted_product_bound_2 n (height_bound_of_log_estimate S) :=
  subobject_ext fun x => by
    simp only [mem_left_projection_iff, mem_block_space_iff_columns_mem, mem_weighted_product_iff]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem left_projection_rank_of_repetition (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) :
    A.local_component_lifting (left_projection_matrix _ _) (replicated_subobject n S) = n * A.local_component_lifting (left_projection_matrix ι κ) S := by
  rw [local_component_eq_to_real (matrix_index_ne_top _ (generated_sublattice_iterate n h)), local_component_eq_to_real (matrix_index_ne_top _ h), replicated_subobject,
    matrix_subspace_measure_reindex _ (.refl _) (t := block_matrix n (left_projection_matrix ι κ)), block_subspace_measure_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [left_projection_matrix, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [left_projection_matrix, Matrix.blockDiagonal_apply]

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
