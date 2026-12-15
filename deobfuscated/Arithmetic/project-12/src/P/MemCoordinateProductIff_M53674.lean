module

public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixFamilies
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have h_loc_24757 : ∀ z : ι → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) z = fun k => z (e.symm k) := fun z =>
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) (fun k i h => by simp [reindexing_matrix, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [h_loc_24757] using hz
  · exact fun h => ⟨_, h, by simp [h_loc_24757]⟩

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf]
  refine mem_finset_inf_iff.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (mem_matrix_preimage_iff.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (matrix_action_eq_reindex (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_restrict {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := exists_perm_iff_constant_on_classes (Equiv.sumComm ι ι') X

theorem swap_submodule_pair (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (is_big_o_finset_sum S S') = is_big_o_finset_sum S' S :=
  ext_apply_of_mem fun _ => by rw [mem_reindex_iff]; exact and_comm

theorem from_cols_kernel_intersection (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥) = is_big_o_finset_sum S' S ⊓ int_102.Sub.exi_108 (fromCols t' t) ⊥ :=
  ext_apply_of_mem fun _ => by
    simp only [mem_reindex_iff, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, arithmetic_action_from_cols, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem generated_sublattice_inf_kernel {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) : A.GeneratedSublattice (S ⊓ int_102.Sub.exi_108 t ⊥) :=
  generated_sublattice_inf hS (generated_sublattice_comap t generated_sublattice_bot_1)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem height_bound_from_blocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : rational_matrix_height_bound a N) (hb : rational_matrix_height_bound b N) (hc : rational_matrix_height_bound c N) (he : rational_matrix_height_bound e N) : rational_matrix_height_bound (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem zero_matrix_height_le_one : rational_matrix_height_bound (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem rational_height_identity [DecidableEq ι] : rational_matrix_height_bound (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrix_height_bound_smul {g : Matrix κ ι ℚ} {N : ℝ} (hg : rational_matrix_height_bound g N) (x : ℚ) : rational_matrix_height_bound (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem rational_matrix_height_bound_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : rational_matrix_height_bound g N) (h : N ≤ N') : rational_matrix_height_bound g N' :=
  fun k i => (hg k i).trans h

theorem exists_rat_matrix_height_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : rational_matrix_height_bound g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ rational_matrix_height_bound g x := by
  obtain ⟨q, hq₀, h_loc_10654⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact h_loc_10654.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem mul_log_two_le_integral_bound_1 (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem matrix_bound_le_of_row_sparse (g : Matrix ι ι ℤ) : integer_matrix_height g ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι) := by
  classical
  rw [integer_matrix_height, scaled_observable_preserves_invariant_tensors, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_cleared_matrix_size_le {g : Matrix κ ι ℚ} (hg : rational_matrix_height_bound g 1) :
    Real.log (valued_linear_size (clear_matrix_denominators g)) ≤ Real.log (rational_matrix_denominator g) := by
  have hd := matrix_denominator_pos g
  have le : valued_linear_size (clear_matrix_denominators g) ≤ rational_matrix_denominator g := Finset.sup_le fun p _ => by
    have e : ((clear_matrix_denominators g p.1 p.2 : ℤ) : ℚ) = rational_matrix_denominator g * g p.1 p.2 := congrFun (congrFun (cast_clear_denominators g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((clear_matrix_denominators g p.1 p.2 : ℤ) : ℚ)| ≤ rational_matrix_denominator g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (valued_linear_size (clear_matrix_denominators g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : SubspaceDegree A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem rational_matrix_weight_le [DecidableEq ι] (hS : A.GeneratedSublattice S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : rational_matrix_height_bound g 1) :
    d.rational_matrix_weight_1 S g ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι) := by
  have hd : (rational_matrix_denominator g : ℚ) ≠ 0 := by exact_mod_cast (matrix_denominator_pos g).ne'
  have hs' : ((rational_matrix_denominator g : ℚ)⁻¹ • s) * cast_int_matrix ℚ (clear_matrix_denominators g) = 1 := by
    rw [cast_clear_denominators, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (clear_matrix_denominators g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (cast_int_matrix ℚ (clear_matrix_denominators g)).mulVec (fun i => (z i : ℚ)) = fun k => ((clear_matrix_denominators g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((rational_matrix_denominator g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have exists_det_difference_representation : local_bound_matrix_image (clear_matrix_denominators g) S = ⊥ := by rw [local_bound_matrix_image, map_bot_of_left_inverse hs', inf_bot_eq]
  have hlg : Fin_101.eta_100 (M := A.M) (S.map g) = Fin_101.eta_100 S := by
    rw [Fin_101.weight_eq_map_add_inf_ker g S, map_bot_of_left_inverse hs, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]
  have := d.prime_degree_bounds_map_cast_int_matrix (clear_matrix_denominators g) S hS inj
  have := matrix_bound_le_of_row_sparse (clear_matrix_denominators g)
  have := mul_le_mul_of_nonneg_left (log_cleared_matrix_size_le hg) (Fin_101.subspace_measure_nonneg_1 S)
  rw [SubspaceDegree.rational_matrix_weight_1, SubspaceDegree.compact_chart_density_gluing, exists_det_difference_representation, d.degree_bound_of_coordinates_mem, hlg]
  linarith

theorem matrix_size_le_reciprocal_bound [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) :
    d.rational_matrix_weight_1 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  have cast : cast_int_matrix ℚ (left_projection_matrix ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [left_projection_matrix, one_apply, eq_comm]
  have exists_chain_preimage : ∀ x : ι' → A.M.W, arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [binary_map_apply_eq_sum, inr_matrix]
  have exists_det_difference_representation : local_bound_matrix_image (left_projection_matrix ι ι') X = is_big_o_finset_sum ⊥ (flat X) := ext_apply_of_mem fun x => by
    simp only [local_bound_matrix_image, cast, mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero, exists_chain_preimage]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, sum_elim_restrict]
  have := d.cut X hX
  have := mul_log_two_le_integral_bound_1 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.density_cast_int_matrix hX, SubspaceDegree.compact_chart_density_gluing, exists_det_difference_representation, d.sum_index_submodule _ _ generated_sublattice_bot_1 (generated_sublattice_comap _ hX), d.degree_bound_of_coordinates_mem,
    ← Fintype.card_sum]
  linarith

theorem rational_matrix_weight_swap {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (swap X) (fromCols t' t) = d.rational_matrix_weight_1 X (fromCols t t') := by
  rw [← d.matrix_weight_reindex (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem projection_weight_le [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) :
    d.rational_matrix_weight_1 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  rw [← rational_matrix_weight_swap d hX, add_comm]
  exact matrix_size_le_reciprocal_bound d (generated_sublattice_map_2 _ hX)

theorem rational_weight_from_cols_sub [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') = d.rational_matrix_weight_1 S' t' -
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← rational_matrix_weight_swap d (generated_sublattice_combine hS hS'), swap_submodule_pair, d.matrix_weight_from_cols hS' hS t' t h, ← from_cols_kernel_intersection,
    rational_matrix_weight_swap d (generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') _)]

theorem rational_matrix_weight_projection_zero [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.GeneratedSublattice X → d.rational_matrix_weight_1 X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.matrix_log_eq_zero_of_map_bot hX (le_bot_iff.1 (map_le_iff_le_comap_1.2 (by rw [matrix_preimage_zero]; exact le_top)))
  have := d.matrix_weight_from_cols hS hS' (0 : Matrix Unit ι ℚ) 0
    ((map_le_iff_le_comap_1.2 (by rw [matrix_preimage_zero]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (generated_sublattice_combine hS hS'), zero hS, matrix_preimage_zero, inf_top_eq] at this
  linarith

theorem block_projection_zero [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← rational_matrix_weight_swap d (generated_sublattice_combine hS hS'), swap_submodule_pair, rational_matrix_weight_projection_zero d hS' hS]

theorem matrix_weight_composition [DecidableEq ι] (hS : A.GeneratedSublattice S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ int_102.Sub.exi_108 (p * g) ⊥ ≤ int_102.Sub.exi_108 (g - 1) ⊥) :
    d.rational_matrix_weight_1 S (p * g) = d.rational_matrix_weight_1 S g + d.rational_matrix_weight_1 (S.map g : A.M.Sub ι) p := by
  have hK := generated_sublattice_inf_kernel hS (p * g)
  rw [← d.rational_matrix_weight_comp hS p g, d.matrix_weight_congr hK h, d.matrix_log_one hK, add_zero]

theorem rational_weight_from_cols_zero (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t' : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rational_matrix_weight_1 S' t' := by
  classical
  have := d.rational_matrix_weight_comp (generated_sublattice_combine hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have exists_det_difference_representation : is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t' ⊥) :=
    ext_apply_of_mem fun x => by
      simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, arithmetic_action_from_cols, zero_matrix_action, zero_add, and_assoc]
  have is_unit_of_matrix_base_change : (is_big_o_finset_sum S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [map_sum_index_from_cols, int_102.Sub.map_one_1, sup_eq_right]
    exact map_le_iff_le_comap_1.2 (by rw [matrix_preimage_zero]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, exists_det_difference_representation, is_unit_of_matrix_base_change, rational_matrix_weight_projection_zero d hS hS',
    rational_matrix_weight_projection_zero d hS (generated_sublattice_inf_kernel hS' _), add_zero, zero_add] at this

theorem rational_weight_from_rows_zero (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rational_matrix_weight_1 S t := by
  classical
  have := d.rational_matrix_weight_comp hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have is_unit_of_matrix_base_change : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = is_big_o_finset_sum (S.map t) ⊥ := ext_apply_of_mem fun y => by
    simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, arithmetic_action_from_rows, zero_matrix_action]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', sum_elim_restrict]⟩
  have house_zero_2 : d.rational_matrix_weight_1 (S ⊓ int_102.Sub.exi_108 t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.matrix_log_eq_zero_of_map_bot (generated_sublattice_inf_kernel hS t) <| le_bot_iff.1 <| map_le_iff_le_comap_1.2 fun x hx => by
      rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_rows, zero_matrix_action, mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, house_zero_2, is_unit_of_matrix_base_change,
    block_projection_zero d (generated_sublattice_map_2 t hS) generated_sublattice_bot_1] at this
  linarith

end PrimeMatrixFamilies
end Ari_102
