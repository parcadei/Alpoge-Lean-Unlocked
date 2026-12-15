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

abbrev block_matrix (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem block_action_apply (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_matrix n t)) x (k, j) = arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) (fun i => x (i, j)) k := by
  simp [Ari_102.binary_map_apply_eq_sum, block_matrix, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem weighted_product_bound_map (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (block_matrix n t) (weighted_product_bound_2 n S) = weighted_product_bound_2 n (prime_degree_bounds_map_cast_int_matrix t S) := by
  refine int_102.Sub.ext fun y => ?_
  simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_weighted_product_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (block_action_apply ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (block_action_apply ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem block_matrix_mul_vec_injective (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (block_matrix n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem block_matrix_log_entry_le (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : block_matrix n t p q ≠ 0) :
    Real.log |(block_matrix n t p q : ℝ)| ≤ r := by
  simp only [block_matrix, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem integer_height_block_matrix (n : ℕ) (t : Matrix κ ι ℤ) : integer_matrix_height (block_matrix n t) = n * integer_matrix_height t := by
  rw [integer_matrix_height, integer_matrix_height, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, block_matrix, Matrix.blockDiagonal_apply, ite_and]

theorem matrix_subspace_measure_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t' (exists_perm_iff_constant_on_classes e S) = A.matrix_subspace_measure t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.local_matrix_error_reindex]

theorem matrix_measure_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.matrix_subspace_measure (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.matrix_subspace_measure t S + A.matrix_subspace_measure t' S' := by
  simp [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.local_matrix_error_block_add, mul_add, ENNReal.tsum_add]

theorem block_subspace_measure_eq_mul (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (block_matrix n t) (weighted_product_bound_2 n S) = n * A.matrix_subspace_measure t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * block_matrix 0 t = 1 := Subsingleton.elim _ _
    simp [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : exists_perm_iff_constant_on_classes (E ι) (is_big_o_finset_sum S (weighted_product_bound_2 n S)) = weighted_product_bound_2 (n + 1) S := int_102.Sub.ext fun x => by
      simp only [FiniteCoordinateOrbit.mem_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff, FiniteCoordinateOrbit.mem_weighted_product_iff, Fin.forall_fin_succ]
      rfl
    rw [← hE, matrix_subspace_measure_reindex (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (block_matrix n t)) ?_, matrix_measure_block_diagonal, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, block_matrix, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem generated_sublattice_weighted_product (n : ℕ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (weighted_product_bound_2 n S) :=
  DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 fun _ => h

theorem OrderedFamilyIso.scale_condition_transfer {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') {α s : ℝ}
    (hs : A.submodule_scale_condition S α s) : A.submodule_scale_condition S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.exists_perm_iff_constant_on_classes e

theorem repeated_space_scale_condition {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.GeneratedSublattice S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.submodule_scale_condition (weighted_product_bound_2 n (prime_degree_bounds_map_cast_int_matrix g S)) (α - r) s) :
    A.submodule_scale_condition (weighted_product_bound_2 n S) α (s + n * A.local_component_lifting g S - n * integer_matrix_height g) := by
  rw [← weighted_product_bound_map] at h
  have := submodule_scale_condition.residue_basis_lifts_of_injective_matrix (α := α) (block_matrix_mul_vec_injective n hg) (by simpa using block_matrix_log_entry_le n hr) h
  rwa [block_subspace_measure_eq_mul, integer_height_block_matrix, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← DenseRationalPlaceSystem.local_component_eq_to_real (DenseRationalPlaceSystem.matrix_index_ne_top g hS)] at this

def replicated_subobject (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ (Fin n)) (weighted_product_bound_2 n S)

theorem ordered_family_iso_iterate (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : OrderedFamilyIso (weighted_product_bound_2 n S) (replicated_subobject n S) :=
  ⟨_, rfl⟩

theorem generated_sublattice_iterate (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (replicated_subobject n S) :=
  DenseRationalPlaceSystem.generated_sublattice_map_2 _ (generated_sublattice_weighted_product n h)

theorem mem_block_space_iff_columns_mem (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (replicated_subobject n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [replicated_subobject, FiniteCoordinateOrbit.mem_reindex_iff, FiniteCoordinateOrbit.mem_weighted_product_iff]
  congr! 2
  ext (_ | _) <;> rfl

theorem flat_of_repeated_subspace (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (replicated_subobject n S) = weighted_product_bound_2 n (flat S) :=
  int_102.Sub.ext fun x => by
    simp only [FiniteCoordinateOrbit.mem_right_pullback_iff, mem_block_space_iff_columns_mem, FiniteCoordinateOrbit.mem_weighted_product_iff]

theorem height_of_repeated_subspace (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    height_bound_of_log_estimate (replicated_subobject n S) = weighted_product_bound_2 n (height_bound_of_log_estimate S) :=
  int_102.Sub.ext fun x => by
    rw [FiniteCoordinateOrbit.variable_pow_eq_sum_iff_map]
    simp only [replicated_subobject, FiniteCoordinateOrbit.mem_reindex_iff, FiniteCoordinateOrbit.mem_weighted_product_iff]
    simp only [FiniteCoordinateOrbit.variable_pow_eq_sum_iff_map, FiniteCoordinateOrbit.projection_action_eq_comp_inl]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem left_projection_rank_of_repetition (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) :
    A.local_component_lifting (left_projection_matrix _ _) (replicated_subobject n S) = n * A.local_component_lifting (left_projection_matrix ι κ) S := by
  rw [DenseRationalPlaceSystem.local_component_eq_to_real (DenseRationalPlaceSystem.matrix_index_ne_top _ (generated_sublattice_iterate n h)), replicated_subobject,
    matrix_subspace_measure_reindex (Equiv.sumProdDistrib _ _ _) (.refl _) (t := block_matrix n (left_projection_matrix ι κ)) ?_, block_subspace_measure_eq_mul]
  · simp [DenseRationalPlaceSystem.local_component_eq_to_real (DenseRationalPlaceSystem.matrix_index_ne_top _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [left_projection_matrix, block_matrix, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
