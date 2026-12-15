module

public import P.OneMatrixAction_M05666

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ShrinkingBallSystem
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem exists_unit_in_column {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem constant_weight_log_bound (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.LogBoundInduction ι S (fun _ => α) 0 X (α * Fin_101.eta_100 S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [sub_eq_bot_of_is_empty S, Fin_101.bottom_weight_eq_zero, mul_zero]
    exact LogBoundInduction.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := exists_unit_in_column hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e 0) S)
    have exists_square_parameter_configuration := LogBoundInduction.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.matrix_subspace_measure (augmented_row_matrix e 0) S + X, ?_⟩
    convert exists_square_parameter_configuration using 1
    simp
    ring

def right_coordinate_count (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def augment_matrix_2 {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def option_sum_equiv_1 {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem augmented_row_mul_eq_augment (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    augment_matrix_2 (g.submatrix id fun i => e (some i)) *
      augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none)) = augment_matrix_2 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, augment_matrix_2, augmented_row_matrix, option_sum_equiv_1, Matrix.one_apply]
  · simp [Matrix.mul_apply, augment_matrix_2, augmented_row_matrix, option_sum_equiv_1, Matrix.one_apply]

omit [Fintype κ] in
theorem right_count_split (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    right_coordinate_count g k = (if g k (e none) = 0 then 0 else 1) + right_coordinate_count (g.submatrix id fun i => e (some i)) k := by
  rw [right_coordinate_count, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem matrix_log_bound {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S) = Fin_101.eta_100 S →
      A.LogBoundInduction κ (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S) b (fun k => c k + right_coordinate_count g k) X y →
      ∃ X', X + A.matrix_subspace_measure (augment_matrix_2 g) S ≤ X' ∧ A.LogBoundInduction (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : augment_matrix_2 g = reindexing_matrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [augment_matrix_2, reindexing_matrix, hk, eq_comm]
    obtain ⟨h0, h_loc_22908⟩ := log_bound_induction_reindex (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_loc_22908 using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [right_coordinate_count]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := exists_unit_in_column hι
    set p := augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : augment_matrix_2 g' * p = augment_matrix_2 g := augmented_row_mul_eq_augment e g
    have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g') (prime_degree_bounds_map_cast_int_matrix p S) = prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S := by rw [auxiliary_space_mul, hmul]
    have h_loc_13512 : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix p S) = Fin_101.eta_100 S := by
      refine le_antisymm (map_size_le _ S) ?_
      rw [← hlg, ← h_loc_2541]
      exact map_size_le _ _
    obtain ⟨X₁, hX, h_loc_22908⟩ := ih (Fin n) (Fintype.card_fin n) g' (prime_degree_bounds_map_cast_int_matrix p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [h_loc_2541, hlg, h_loc_13512])
      (by
        rw [h_loc_2541]
        convert h using 2 with k
        rw [right_count_split e g k, add_assoc])
    have exists_square_parameter_configuration := LogBoundInduction.step (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [option_sum_equiv_1] using hab k (e none) (by simpa using hj))
      (by convert h_loc_22908 using 1 <;> funext j <;> cases j <;> simp [option_sum_equiv_1])
    refine ⟨A.matrix_subspace_measure p S + X₁, ?_, ?_⟩
    · calc X + A.matrix_subspace_measure (augment_matrix_2 g) S
          ≤ X + (A.matrix_subspace_measure (augment_matrix_2 g') (prime_degree_bounds_map_cast_int_matrix p S) + A.matrix_subspace_measure p S) := by
            rw [← hmul]
            exact add_le_add_right (matrix_subspace_measure_mul _ _ S) _
        _ = A.matrix_subspace_measure p S + (X + A.matrix_subspace_measure (augment_matrix_2 g') (prime_degree_bounds_map_cast_int_matrix p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, h_loc_13512] at exists_square_parameter_configuration
      simpa [option_sum_equiv_1] using exists_square_parameter_configuration

open Classical in
def outer_block_inclusion (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inr_matrix κ μ)

omit [Fintype κ] in
theorem inclusion_mul_vec (x : ι ⊕ μ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (outer_block_inclusion ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [binary_map_apply_eq_sum, outer_block_inclusion, inr_matrix, Matrix.one_apply]

theorem inclusion_transpose_mul_self_1 [DecidableEq ι] [DecidableEq μ] : (outer_block_inclusion ι κ μ).transpose * outer_block_inclusion ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, outer_block_inclusion, inr_matrix, Matrix.one_apply, eq_comm]

theorem augmented_matrix_mul_eq_block_diagonal [DecidableEq μ] (g : Matrix κ ι ℤ) :
    augment_matrix_2 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * outer_block_inclusion ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, augment_matrix_2, outer_block_inclusion, inr_matrix, Matrix.one_apply, eq_comm]

theorem insert_bottom_subspace (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    prime_degree_bounds_map_cast_int_matrix (outer_block_inclusion ι κ μ) (is_big_o_finset_sum S S') = is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S') := by
  refine subobject_ext fun z => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, inclusion_mul_vec]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem auxiliary_space_pairing_eq [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks g 0 0 1) (is_big_o_finset_sum S S') = is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, arithmeticAction_1 A.M.W (cast_int_matrix ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (arithmeticAction_1 A.M.W (cast_int_matrix ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [binary_map_apply_eq_sum, Matrix.one_apply]
  refine subobject_ext fun z => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem finset_sum_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    exists_perm_iff_constant_on_classes (Equiv.sumAssoc ι κ μ).symm (is_big_o_finset_sum S (is_big_o_finset_sum T S')) = is_big_o_finset_sum (is_big_o_finset_sum S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [binary_map_apply_eq_sum, reindexing_matrix, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine subobject_ext fun z => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem sum_log_count_append_zero (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + right_coordinate_count (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = integer_matrix_height g := by
  simp [integer_matrix_height, right_coordinate_count, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.LogBoundInduction (κ ⊕ μ) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrix_subspace_measure g S ≤ X' ∧ y - integer_matrix_height g ≤ y' ∧
      A.LogBoundInduction ((ι ⊕ κ) ⊕ μ) (is_big_o_finset_sum (is_big_o_finset_sum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := augment_matrix_2 (Matrix.fromRows g 0) with ht
  have hnew : prime_degree_bounds_map_cast_int_matrix t (is_big_o_finset_sum S (is_big_o_finset_sum ⊥ S')) = is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S' := by
    rw [← insert_bottom_subspace, auxiliary_space_mul, augmented_matrix_mul_eq_block_diagonal, auxiliary_space_pairing_eq]
  have hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t (is_big_o_finset_sum S (is_big_o_finset_sum ⊥ S'))) = Fin_101.eta_100 (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, Fin_101.measure_sum_index_submodule, Fin_101.measure_sum_index_submodule, Fin_101.measure_sum_index_submodule, Fin_101.bottom_weight_eq_zero, zero_add, rank_image_of_injective hg]
  have h_loc_6126 : A.matrix_subspace_measure g S ≤ A.matrix_subspace_measure t (is_big_o_finset_sum S (is_big_o_finset_sum ⊥ S')) := by
    calc A.matrix_subspace_measure g S = A.matrix_subspace_measure (t * outer_block_inclusion ι κ μ) (is_big_o_finset_sum S S') := by
          simp [ht, augmented_matrix_mul_eq_block_diagonal, matrix_subspace_measure, local_matrix_error_block_add, matrix_defect_eq_zero_of_left_inverse _ (Matrix.one_mul 1)]
      _ ≤ _ := matrix_subspace_measure_mul _ _ _
      _ = _ := by rw [matrix_subspace_measure_of_left_inverse inclusion_transpose_mul_self_1, add_zero, insert_bottom_subspace]
  obtain ⟨y', hy, h_loc_18314⟩ := h.count_1 (right_coordinate_count (Matrix.fromRows g 0))
  rw [sum_log_count_append_zero] at hy
  rw [← hnew] at h_loc_18314
  obtain ⟨X', hX, h_loc_22908⟩ := matrix_log_bound _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg h_loc_18314
  refine ⟨X', y', (add_le_add_right h_loc_6126 _).trans hX, hy, ?_⟩
  have := h_loc_22908.exists_perm_iff_constant_on_classes (Equiv.sumAssoc ι κ μ).symm
  rw [finset_sum_assoc] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end ShrinkingBallSystem
end Ari_102
