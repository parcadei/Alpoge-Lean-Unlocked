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

private theorem permutation_matrix_action (e : ι ≃ κ) (y : ι → A.M.W) :
    arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [reindexing_matrix, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [reindexing_matrix]

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine int_102.Sub.variable_pow_eq_sum_iff_map.trans ⟨?_, fun h => ⟨_, h, by rw [permutation_matrix_action]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [permutation_matrix_action] using hy
theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  weighted_atlas_transform.mem_coordinate_product_iff U x
omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_restrict {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := exists_perm_iff_constant_on_classes (Equiv.sumComm ι ι') X

theorem swap_submodule_pair (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (is_big_o_finset_sum S S') = is_big_o_finset_sum S' S := by
  ext x
  simp only [swap, mem_reindex_iff, mem_sum_index_submodule_iff]
  exact and_comm
theorem from_cols_kernel_intersection (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥) =
      is_big_o_finset_sum S' S ⊓ int_102.Sub.exi_108 (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, mem_reindex_iff, inf_val, Submodule.mem_inf, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, bot_val,
    Submodule.mem_bot, arithmetic_action_from_cols]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem generated_sublattice_inf_kernel {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) :
    A.GeneratedSublattice (S ⊓ int_102.Sub.exi_108 t ⊥) :=
  generated_sublattice_inf hS (generated_sublattice_comap t generated_sublattice_bot_1)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem height_bound_from_blocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : rational_matrix_height_bound a N) (hb : rational_matrix_height_bound b N) (hc : rational_matrix_height_bound c N) (he : rational_matrix_height_bound e N) :
    rational_matrix_height_bound (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem zero_matrix_height_le_one : rational_matrix_height_bound (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem rational_height_identity [DecidableEq ι] : rational_matrix_height_bound (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem matrix_height_bound_smul {g : Matrix κ ι ℚ} {N : ℝ} (hg : rational_matrix_height_bound g N) (x : ℚ) :
    rational_matrix_height_bound (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem rational_matrix_height_bound_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : rational_matrix_height_bound g N) (h : N ≤ N') : rational_matrix_height_bound g N' :=
  fun k i => (hg k i).trans h
theorem exists_rat_matrix_height_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : rational_matrix_height_bound g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ rational_matrix_height_bound g x := by
  obtain ⟨q, hq, h_loc_10654⟩ := exists_rat_btwn hN
  by_cases eva_108 : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 eva_108)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le h_loc_10654.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, h_loc_10654.le, fun k i => (eva_108 ⟨(k, i)⟩).elim⟩
theorem mul_log_two_le_integral_bound_1 (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  unfold scaled_observable_preserves_invariant_tensors
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem matrix_bound_le_of_row_sparse (g : Matrix ι ι ℤ) : integer_matrix_height g ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι) := by
  unfold integer_matrix_height scaled_observable_preserves_invariant_tensors
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem log_cleared_matrix_size_le {g : Matrix κ ι ℚ} (hg : rational_matrix_height_bound g 1) :
    Real.log (valued_linear_size (clear_matrix_denominators g)) ≤ Real.log (rational_matrix_denominator g) := by
  have hle : valued_linear_size (clear_matrix_denominators g) ≤ rational_matrix_denominator g := Finset.sup_le fun p _ => by
    have e : ((clear_matrix_denominators g p.1 p.2 : ℤ) : ℝ) = rational_matrix_denominator g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (cast_clear_denominators g) p.1) p.2
    have : (((clear_matrix_denominators g p.1 p.2).natAbs : ℕ) : ℝ) ≤ rational_matrix_denominator g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (valued_linear_size (clear_matrix_denominators g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : SubspaceDegree A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem rational_matrix_weight_le [DecidableEq ι] (hS : A.GeneratedSublattice S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : rational_matrix_height_bound g 1) :
    d.rational_matrix_weight_1 S g ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι) := by
  have hc : (rational_matrix_denominator g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (matrix_denominator_pos g).ne'
  have hu := cast_clear_denominators g
  have hK : S ⊓ int_102.Sub.exi_108 g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (arithmeticAction_1 A.M.W s) ((Submodule.mem_bot ℚ).1 (mem_matrix_preimage_iff.1 hx.2))
    rw [matrix_action_comp_1, hs, one_matrix_action, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (clear_matrix_denominators g).mulVec := fun v w hvw => by
    have h₀ : (clear_matrix_denominators g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : cast_int_matrix ℚ (clear_matrix_denominators g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (clear_matrix_denominators g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have h_loc_2541 := d.prime_degree_bounds_map_cast_int_matrix (clear_matrix_denominators g) S hS hinj
  have hlg := Fin_101.weight_eq_map_add_inf_ker g S
  rw [hK, Fin_101.bottom_weight_eq_zero, add_zero] at hlg
  have exh_100 := mul_le_mul_of_nonneg_left (log_cleared_matrix_size_le hg) (Fin_101.subspace_measure_nonneg_1 S)
  have hrows := matrix_bound_le_of_row_sparse (clear_matrix_denominators g)
  rw [SubspaceDegree.rational_matrix_weight_1, SubspaceDegree.compact_chart_density_gluing, DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, hu, matrix_map_unit_smul hc.isUnit, hK,
    d.degree_bound_of_coordinates_mem, map_unit_smul hc.isUnit, ← hlg]
  rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, hu, map_unit_smul hc.isUnit] at h_loc_2541
  linarith
private theorem left_projection_eq_from_cols [DecidableEq ι] :
    cast_int_matrix ℚ (left_projection_matrix ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [left_projection_matrix]
    · simp [left_projection_matrix, Matrix.one_apply, h, Ne.symm h]
  · simp [left_projection_matrix]
private theorem right_inclusion_matrix_action (y : ι' → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [binary_map_apply_eq_sum, inr_matrix]
  · rw [binary_map_apply_eq_sum, Finset.sum_eq_single k (fun k' _ h => by simp [inr_matrix, Ne.symm h]) (by simp)]
    simp [inr_matrix]
theorem matrix_size_le_reciprocal_bound [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) :
    d.rational_matrix_weight_1 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  have hk : DenseRationalPlaceSystem.local_bound_matrix_image (left_projection_matrix ι ι') X = is_big_o_finset_sum ⊥ (DenseRationalPlaceSystem.flat X) := by
    ext x
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.flat, left_projection_eq_from_cols, inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_sum_index_submodule_iff,
      bot_val, Submodule.mem_bot, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero, right_inclusion_matrix_action]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, sum_elim_restrict]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, sum_elim_restrict] at hx
      exact ⟨hx, h₀⟩
  have h_loc_11894 := d.cut X hX
  have h₂ := mul_log_two_le_integral_bound_1 (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at h_loc_11894 h₂
  rw [← left_projection_eq_from_cols, d.density_cast_int_matrix hX, SubspaceDegree.compact_chart_density_gluing, hk, d.sum_index_submodule _ _ generated_sublattice_bot_1 (generated_sublattice_comap _ hX),
    d.degree_bound_of_coordinates_mem]
  have hs : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (left_projection_matrix ι ι') X = DenseRationalPlaceSystem.height_bound_of_log_estimate X := rfl
  rw [hs]
  push_cast at h_loc_11894 h₂
  linarith
theorem rational_matrix_weight_swap {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (swap X) (fromCols t' t) = d.rational_matrix_weight_1 X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.matrix_weight_reindex _ _ hX _
theorem projection_weight_le [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) :
    d.rational_matrix_weight_1 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  rw [← rational_matrix_weight_swap d hX, Nat.add_comm]
  exact matrix_size_le_reciprocal_bound d (generated_sublattice_map_2 _ hX)

theorem rational_weight_from_cols_sub [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') = d.rational_matrix_weight_1 S' t' -
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← rational_matrix_weight_swap d (generated_sublattice_combine hS hS'), swap_submodule_pair, d.matrix_weight_from_cols hS' hS t' t h, ← from_cols_kernel_intersection,
    rational_matrix_weight_swap d (generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') _)]
private theorem rational_weight_from_cols_zero_1 (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t' : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rational_matrix_weight_1 S' t' := by
  have h := d.matrix_weight_block_diagonal_1 hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.matrix_log_eq_zero_of_map_bot hS (map_zero_matrix S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.matrix_weight_reindex (Equiv.refl _) (Equiv.emptySum Empty κ) (generated_sublattice_combine hS hS') _)
  congr 1
  · ext x
    rw [mem_reindex_iff]
    rfl
theorem rational_matrix_weight_projection_zero [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [rational_weight_from_cols_zero_1 d hS hS', d.matrix_log_one hS']
theorem block_projection_zero [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← rational_matrix_weight_swap d (generated_sublattice_combine hS hS'), swap_submodule_pair, rational_weight_from_cols_zero_1 d hS' hS, d.matrix_log_one hS]
theorem matrix_weight_composition [DecidableEq ι] (hS : A.GeneratedSublattice S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ int_102.Sub.exi_108 (p * g) ⊥ ≤ int_102.Sub.exi_108 (g - 1) ⊥) :
    d.rational_matrix_weight_1 S (p * g) = d.rational_matrix_weight_1 S g + d.rational_matrix_weight_1 (S.map g : A.M.Sub ι) p := by
  have hK := generated_sublattice_inf_kernel hS (p * g)
  have := d.rational_matrix_weight_comp hS p g
  rwa [d.matrix_weight_congr hK h, d.matrix_log_one hK, add_zero] at this
theorem rational_weight_from_cols_zero (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t' : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rational_matrix_weight_1 S' t' :=
  rational_weight_from_cols_zero_1 d hS hS' t'
theorem rational_weight_from_rows_zero (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rational_matrix_weight_1 S t := by
  have h := d.matrix_weight_block_diagonal_1 hS (generated_sublattice_bot_1 (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.matrix_log_eq_zero_of_map_bot generated_sublattice_bot_1 (map_bot_1 _), add_zero] at h
  rw [← h, ← d.matrix_weight_reindex (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [mem_reindex_iff, mem_sum_index_submodule_iff]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end PrimeMatrixFamilies
end Ari_102
