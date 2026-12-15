module
public import P.LocalLiftingMulAddKernel_M66627

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace has_hilbert_growth
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem integer_matrix_height_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    integer_matrix_height (fromRows g g') = integer_matrix_height g + integer_matrix_height g' := by
  rw [integer_matrix_height, Fintype.sum_sum_type]
  rfl

theorem matrix_bound_le_of_row_sparse {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    integer_matrix_height g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold integer_matrix_height
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem mul_log_le_integral_bound {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · unfold scaled_observable_preserves_invariant_tensors
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem mul_log_two_le_integral_bound (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · exact mul_log_le_integral_bound two_pos (by norm_cast; omega)

theorem log_linear_size_le {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (valued_linear_size g) ≤ Real.log q := by
  rcases (valued_linear_size g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {S S' : A.M.Sub ι}

theorem matrix_image_height_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.compact_chart_density_gluing S g ≤ Fin_101.eta_100 S * Real.log q + integer_matrix_height g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have exists_det_difference_representation : local_bound_matrix_image g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← matrix_kernel_intersection s g S, hs, inf_binary_row_kernel hc' (t := 1) (by rw [has_hilbert_growth.cast_int_matrix_zsmul, has_hilbert_growth.map_int_cast_one_matrix]) S,
      int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq]
    exact bot_inf_eq _
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [exists_det_difference_representation, degree_bound_of_coordinates_mem]
  linarith [d.prime_degree_bounds_map_cast_int_matrix g S hS hinj, mul_le_mul_of_nonneg_left (log_linear_size_le hq) (Fin_101.subspace_measure_nonneg_1 S)]

theorem projection_height_le_card_mul_log_two {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) :
    d.compact_chart_density_gluing X (left_projection_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [left_projection_image_eq, d.sum_index_submodule _ _ (int_102.GeneratedSublattice.bot ι) (generated_sublattice_comap _ hX), degree_bound_of_coordinates_mem, zero_add]
  linarith [d.cut X hX]

theorem scalar_matrix_degree_eq_rank_mul_log (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) :
    d.compact_chart_density_gluing S (q • inr_matrix κ ι) = Fin_101.eta_100 S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (inr_matrix κ ι)ᵀ * inr_matrix κ ι = 1 := by
    ext i j
    simp [inr_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [density_smul d hS hq, split_matrix_decomposition d hsplit, right_inclusion_image_eq_sum, d.sum_index_submodule _ _ (int_102.GeneratedSublattice.bot κ) hS, degree_bound_of_coordinates_mem]
  simp [is_big_o_finset_sum, Fin_101.measure_sum_index_submodule, Fin_101.bottom_weight_eq_zero]

theorem valuation_bound_linear_combination (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.compact_chart_density_gluing S t ≤ Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log q + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := chart_density_change_basis d hS (left_projection_matrix κ ι) g
  rw [show left_projection_matrix κ ι * g = t by ext k i; simp [g, left_projection_matrix, Matrix.mul_apply]] at hmul
  have exists_det_difference_representation : d.compact_chart_density_gluing (local_bound_matrix_image t S) g = Fin_101.eta_100 (local_bound_matrix_image t S) * Real.log q := by
    rw [matrix_relation_of_equal_tests d (t' := (q : ℤ) • inr_matrix κ ι), scalar_matrix_degree_eq_rank_mul_log d (generated_sublattice_map_3 t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_inf_iff_1.1 hx).2)
      refine int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, binary_map_apply_eq_sum, inr_matrix, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S)
  have hrows := matrix_bound_le_of_row_sparse (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have polynomial_span_condition_holds := projection_height_le_card_mul_log_two d (generated_sublattice_map_2 (cast_int_matrix ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows polynomial_span_condition_holds
  linarith [matrix_image_height_bound d hS hq' hs hg, mul_log_two_le_integral_bound (Fintype.card ι + Fintype.card κ),
    mul_log_le_integral_bound (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem generated_sup_and_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.deg S + d.deg S' + A.local_component_lifting (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.GeneratedSublattice (is_big_o_finset_sum S S') := int_102.GeneratedSublattice.sum_index_submodule hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have finite_family_of_valuation_bound : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, finite_family_of_valuation_bound] using congrArg (s *ᵥ ·) h
  have hpu : left_projection_matrix ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, left_projection_matrix, Matrix.mul_apply]
  have h_loc_2541 := d.prime_degree_bounds_map_cast_int_matrix u _ hX hinj
  rw [local_lifting_eq_zero_of_left_inverse finite_family_of_valuation_bound, d.sum_index_submodule _ _ hS hS'] at h_loc_2541
  have hsup := mul_le_mul_of_nonneg_left (log_linear_size_le (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (Fin_101.subspace_measure_nonneg_1 (is_big_o_finset_sum S S'))
  have hrows := matrix_bound_le_of_row_sparse (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have h_loc_11894 := d.cut _ (generated_sublattice_map_2 (cast_int_matrix ℚ u) hX)
  have h_loc_6126 := local_lifting_mul_add_kernel d hX (left_projection_matrix ι ι) u
  rw [hpu, local_lifting_eq_zero_of_left_inverse finite_family_of_valuation_bound, local_lifting_eq_zero_of_left_inverse finite_family_of_valuation_bound, add_zero, add_zero] at h_loc_6126
  have h_loc_19495 : height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix u (is_big_o_finset_sum S S')) = S ⊔ S' := by
    unfold height_bound_of_log_estimate prime_degree_bounds_map_cast_int_matrix is_big_o_finset_sum
    rw [int_102.Sub.ring_map_comp_compatible, ← has_hilbert_growth.rat_cast_matrix_mul, hpu, has_hilbert_growth.cast_int_matrix_from_cols_1, has_hilbert_growth.map_int_cast_one_matrix, int_102.Sub.map_sum_index_from_cols,
      int_102.Sub.map_one_1, int_102.Sub.map_one_1]
  have hact : ∀ x, arithmeticAction_1 A.M.W (cast_int_matrix ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, binary_map_apply_eq_sum, Fintype.sum_sum_type, Matrix.one_apply]
  have exists_chain_preimage : flat (prime_degree_bounds_map_cast_int_matrix u (is_big_o_finset_sum S S')) = S ⊓ S' := by
    refine int_102.Sub.ext_apply_of_mem fun y => ?_
    simp only [flat, prime_degree_bounds_map_cast_int_matrix, is_big_o_finset_sum, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_sum_index_submodule_iff,
      right_inclusion_matrix_action, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, h_loc_19495, exists_chain_preimage] at hrows h_loc_11894 hsup
  have abv_100 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left abv_100 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end has_hilbert_growth
end Ari_102
