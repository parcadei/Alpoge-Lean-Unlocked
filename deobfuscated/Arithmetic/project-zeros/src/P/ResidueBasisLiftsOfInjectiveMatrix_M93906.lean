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
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem exists_log_bound_induction_zero (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.LogBoundInduction ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, LogBoundInduction.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := exists_unit_in_column hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e 0) S)
    have hX' : A.LogBoundInduction (Fin n) (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := LogBoundInduction.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem constant_weight_log_bound (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.LogBoundInduction ι S (fun _ => α) 0 X (α * Fin_101.eta_100 S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := exists_log_bound_induction_zero (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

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
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [augment_matrix_2, augmented_row_matrix, option_sum_equiv_1, Matrix.mul_apply, Matrix.one_apply]
  · simp [augment_matrix_2, augmented_row_matrix, option_sum_equiv_1, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem right_count_split (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    right_coordinate_count g k = (if g k (e none) = 0 then 0 else 1) + right_coordinate_count (g.submatrix id fun i => e (some i)) k := by
  unfold right_coordinate_count
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem matrix_log_bound {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S) = Fin_101.eta_100 S →
      A.LogBoundInduction κ (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S) b (fun k => c k + right_coordinate_count g k) X y →
      ∃ X', X + A.matrix_subspace_measure (augment_matrix_2 g) S ≤ X' ∧ A.LogBoundInduction (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : augment_matrix_2 g = reindexing_matrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [augment_matrix_2, reindexing_matrix, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := log_bound_induction_reindex (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [right_coordinate_count]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := exists_unit_in_column hι
    have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 (g.submatrix id fun i => e (some i)))
        (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 g) S := by
      rw [auxiliary_space_mul, augmented_row_mul_eq_augment]
    have h_le_3549 := map_size_le (cast_int_matrix ℚ (augment_matrix_2 (g.submatrix id fun i => e (some i))))
      (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have h_loc_10168 := map_size_le (cast_int_matrix ℚ (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have h_loc_7346 : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = Fin_101.eta_100 S := by
      change Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix _ _) ≤ _ at h_le_3549
      rw [h_loc_2541, hlg] at h_le_3549
      exact le_antisymm h_loc_10168 h_le_3549
    have h_loc_22908 : A.LogBoundInduction κ (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 (g.submatrix id fun i => e (some i)))
        (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + right_coordinate_count (g.submatrix id fun i => e (some i)) k) X y := by
      rw [h_loc_2541]
      convert h using 1
      funext k
      rw [right_count_split e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [h_loc_2541, hlg, h_loc_7346]) h_loc_22908
    have h_exists_120 : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (option_sum_equiv_1 e κ none) - Sum.elim a b (option_sum_equiv_1 e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [option_sum_equiv_1, abs_neg] using hab k (e none) hk
    have hsub : A.LogBoundInduction (Fin n ⊕ κ) (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (option_sum_equiv_1 e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (option_sum_equiv_1 e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [option_sum_equiv_1]
      · funext j
        rcases j with i | k <;> simp [option_sum_equiv_1]
    have hs := LogBoundInduction.step (option_sum_equiv_1 e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y h_exists_120 hsub
    refine ⟨A.matrix_subspace_measure (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.matrix_subspace_measure (augment_matrix_2 g) S
          = X + A.matrix_subspace_measure (augment_matrix_2 (g.submatrix id fun i => e (some i)) *
              augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [augmented_row_mul_eq_augment]
        _ ≤ X + (A.matrix_subspace_measure (augment_matrix_2 (g.submatrix id fun i => e (some i)))
              (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.matrix_subspace_measure (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact matrix_subspace_measure_mul _ _ _
        _ ≤ X₁ + A.matrix_subspace_measure (augmented_row_matrix (option_sum_equiv_1 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [h_loc_7346]
      simp [option_sum_equiv_1]

open Classical in
def outer_block_inclusion (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inr_matrix κ μ)

omit [Fintype κ] in
theorem inclusion_mul_vec (x : ι ⊕ μ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (outer_block_inclusion ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [Ari_102.binary_map_apply_eq_sum, outer_block_inclusion, cast_int_matrix, inr_matrix, Fintype.sum_sum_type, Matrix.one_apply]

theorem inclusion_transpose_mul_self_1 [DecidableEq ι] [DecidableEq μ] : (outer_block_inclusion ι κ μ).transpose * outer_block_inclusion ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, outer_block_inclusion, inr_matrix, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem augmented_matrix_mul_eq_block_diagonal [DecidableEq μ] (g : Matrix κ ι ℤ) :
    augment_matrix_2 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * outer_block_inclusion ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [augment_matrix_2, outer_block_inclusion, inr_matrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem insert_bottom_subspace (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    prime_degree_bounds_map_cast_int_matrix (outer_block_inclusion ι κ μ) (is_big_o_finset_sum S S') = is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S') := by
  apply subobject_ext
  intro x
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, inclusion_mul_vec]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem matrix_action_from_blocks [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (arithmeticAction_1 A.M.W (cast_int_matrix ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [Ari_102.binary_map_apply_eq_sum, Fintype.sum_sum_type, Matrix.one_apply]

theorem auxiliary_space_pairing_eq [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks g 0 0 1) (is_big_o_finset_sum S S') = is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S' := by
  apply subobject_ext
  intro x
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, matrix_action_from_blocks]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem permutation_matrix_action {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexing_matrix]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [reindexing_matrix, hk]
  · simp

theorem finset_sum_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    exists_perm_iff_constant_on_classes (Equiv.sumAssoc ι κ μ).symm (is_big_o_finset_sum S (is_big_o_finset_sum T S')) = is_big_o_finset_sum (is_big_o_finset_sum S T) S' := by
  apply subobject_ext
  intro x
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, permutation_matrix_action]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem sum_log_count_append_zero (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + right_coordinate_count (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = integer_matrix_height g := by
  simp [integer_matrix_height, right_coordinate_count, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.LogBoundInduction (κ ⊕ μ) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrix_subspace_measure g S ≤ X' ∧ y - integer_matrix_height g ≤ y' ∧
      A.LogBoundInduction ((ι ⊕ κ) ⊕ μ) (is_big_o_finset_sum (is_big_o_finset_sum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (outer_block_inclusion ι κ μ).transpose * outer_block_inclusion ι κ μ = 1 := inclusion_transpose_mul_self_1
  have h_inj_95 : Function.Injective (outer_block_inclusion ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (outer_block_inclusion ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S')) =
      prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (is_big_o_finset_sum S S') := by
    rw [← insert_bottom_subspace, auxiliary_space_mul, augmented_matrix_mul_eq_block_diagonal]
  have hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augment_matrix_2 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S'))) =
      Fin_101.eta_100 (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S')) := by
    rw [hA, rank_image_of_injective hinj, ← insert_bottom_subspace, rank_image_of_injective h_inj_95]
  have hfb : A.matrix_subspace_measure (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (is_big_o_finset_sum S S') = A.matrix_subspace_measure g S := by
    unfold DenseRationalPlaceSystem.matrix_subspace_measure
    congr 1
    funext ℓ
    rw [local_matrix_error_block_add, matrix_defect_eq_zero_of_left_inverse ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have h_loc_6126 : A.matrix_subspace_measure g S ≤
      A.matrix_subspace_measure (augment_matrix_2 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← augmented_matrix_mul_eq_block_diagonal, ← insert_bottom_subspace]
    exact (matrix_subspace_measure_mul _ _ _).trans_eq (by rw [matrix_subspace_measure_of_left_inverse hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.count_1 (right_coordinate_count (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', h_loc_22908⟩ := matrix_log_bound (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (is_big_o_finset_sum S (is_big_o_finset_sum (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, auxiliary_space_pairing_eq]; exact h₁)
  have hp := h_loc_22908.exists_perm_iff_constant_on_classes (Equiv.sumAssoc ι κ μ).symm
  rw [finset_sum_assoc] at hp
  refine ⟨X', y₁, (add_le_add le_rfl h_loc_6126).trans hX', ?_, ?_⟩
  · rw [← sum_log_count_append_zero g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end ShrinkingBallSystem
end Ari_102
