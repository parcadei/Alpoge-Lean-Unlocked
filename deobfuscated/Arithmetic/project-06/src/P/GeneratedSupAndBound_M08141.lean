module

public import P.LocalLiftingMulAddKernel_M66627

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace has_hilbert_growth
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem integer_matrix_height_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : integer_matrix_height (fromRows g g') = integer_matrix_height g + integer_matrix_height g' :=
  Fintype.sum_sum_type _

theorem matrix_bound_le_of_row_sparse {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    integer_matrix_height g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [integer_matrix_height, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem mul_log_le_integral_bound {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem mul_log_two_le_integral_bound (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_log_le_integral_bound two_pos     (by linarith)

theorem log_linear_size_le {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (valued_linear_size g) ≤ Real.log q := by
  rcases (valued_linear_size g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {S S' : A.M.Sub ι}

theorem matrix_image_height_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.compact_chart_density_gluing S g ≤ Fin_101.eta_100 S * Real.log q + integer_matrix_height g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • cast_int_matrix ℚ s) * cast_int_matrix ℚ g = 1 := by
    rw [Matrix.smul_mul, ← rat_cast_matrix_mul, hs, cast_int_matrix_zsmul, map_int_cast_one_matrix, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.prime_degree_bounds_map_cast_int_matrix g S hS inj
  have := mul_le_mul_of_nonneg_left (log_linear_size_le hq) (Fin_101.subspace_measure_nonneg_1 S)
  rw [SubspaceDegree.compact_chart_density_gluing, local_bound_matrix_image, map_bot_of_left_inverse hs', inf_bot_eq, degree_bound_of_coordinates_mem]
  linarith

theorem projection_height_le_card_mul_log_two {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) :
    d.compact_chart_density_gluing X (left_projection_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [SubspaceDegree.compact_chart_density_gluing, left_projection_image_eq, d.sum_index_submodule _ _ generated_sublattice_bot_1 (generated_sublattice_comap _ hX), degree_bound_of_coordinates_mem]
  linarith

theorem scalar_matrix_degree_eq_rank_mul_log (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) :
    d.compact_chart_density_gluing S (q • inr_matrix κ ι) = Fin_101.eta_100 S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inr_matrix κ ι = 1 := by
    ext i j
    simp [mul_apply, inr_matrix, one_apply]
  rw [density_smul d hS hq, split_matrix_decomposition d split, right_inclusion_image_eq_sum, d.sum_index_submodule _ _ generated_sublattice_bot_1 hS, degree_bound_of_coordinates_mem, Fin_101.measure_sum_index_submodule, Fin_101.bottom_weight_eq_zero]
  ring

theorem valuation_bound_linear_combination (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.compact_chart_density_gluing S t ≤ Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log q + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : left_projection_matrix κ ι * g = t := by
    ext k i
    simp [g, mul_apply, left_projection_matrix]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have h_le_2513 : local_bound_matrix_image t S ≤ exi_108 (cast_int_matrix ℚ g - cast_int_matrix ℚ ((q : ℤ) • inr_matrix κ ι)) ⊥ := fun x hx => by
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, sub_eq_zero, cast_int_matrix_from_rows, arithmetic_action_from_rows, mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2),
      cast_int_matrix_zsmul, cast_int_matrix_zsmul, matrix_action_smul, matrix_action_smul, map_int_cast_one_matrix, one_matrix_action, right_inclusion_matrix_action]
    ext (k | i) <;> simp
  have hmul := chart_density_change_basis d hS (left_projection_matrix κ ι) g
  rw [proj, matrix_relation_of_equal_tests d h_le_2513, scalar_matrix_degree_eq_rank_mul_log d (generated_sublattice_map_3 t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have h_loc_2541 := matrix_image_height_bound d hS hq' left norm
  have h_loc_11894 := projection_height_le_card_mul_log_two d (generated_sublattice_map_2 (cast_int_matrix ℚ g) hS)
  have hrows := matrix_bound_le_of_row_sparse (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := mul_log_le_integral_bound (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := mul_log_two_le_integral_bound (Fintype.card (κ ⊕ ι))
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S, add_mul] at h_loc_2541
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem generated_sup_and_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.deg S + d.deg S' + A.local_component_lifting (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := generated_sublattice_combine hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : left_projection_matrix ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, left_projection_matrix]
  have cast : cast_int_matrix ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have h_loc_19495 : height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix g (is_big_o_finset_sum S S')) = S ⊔ S' := by
    rw [height_bound_of_log_estimate, ← prime_degree_bounds_map_cast_int_matrix, ← arithmetic_action_mul_image, proj, prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_from_cols_1, map_int_cast_one_matrix, map_sum_index_from_cols, int_102.Sub.map_one_1, int_102.Sub.map_one_1]
  have exists_chain_preimage : flat (prime_degree_bounds_map_cast_int_matrix g (is_big_o_finset_sum S S')) = S ⊓ S' := ext_apply_of_mem fun y => by
    simp only [mem_matrix_preimage_iff, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_sum_index_submodule_iff, right_inclusion_matrix_action, cast, matrix_action_from_blocks, one_matrix_action, zero_matrix_action, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : integer_matrix_height g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (integer_matrix_height_from_rows (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (matrix_bound_le_of_row_sparse fun k => ?_)
      (matrix_bound_le_of_row_sparse fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have h_loc_6126 := local_lifting_mul_add_kernel d hX (left_projection_matrix ι ι) g
  rw [proj, local_lifting_eq_zero_of_left_inverse split, local_lifting_eq_zero_of_left_inverse split] at h_loc_6126
  have h_loc_2541 := matrix_image_height_bound d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [split_matrix_decomposition d split, d.sum_index_submodule _ _ hS hS', Nat.cast_one, Real.log_one] at h_loc_2541
  have h_loc_11894 := d.cut _ (generated_sublattice_map_2 (cast_int_matrix ℚ g) hX)
  rw [h_loc_19495, exists_chain_preimage, Fintype.card_sum] at h_loc_11894
  have log_three_mul_bounds : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have derivation_basis_independence_criterion := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at h_loc_11894
  nlinarith

end has_hilbert_growth
end Ari_102
