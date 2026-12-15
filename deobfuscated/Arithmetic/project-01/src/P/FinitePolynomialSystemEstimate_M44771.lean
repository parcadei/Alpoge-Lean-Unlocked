module

public import P.MemCoordinateProductIff_M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixFamilies
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev finite_polynomial_system_estimate {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev exists_rational_shift_diagonal (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem matrix_kernel_intersection_bound [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥) :
    (is_big_o_finset_sum (S ⊓ int_102.Sub.exi_108 t ⊥) S').map (finite_polynomial_system_estimate (-g)) = is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, arithmeticAction_1 A.M.W t' b = arithmeticAction_1 A.M.W t (arithmeticAction_1 A.M.W g b) := fun b hb => by
    have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (h₂ hb))
    rwa [matrix_action_sub, matrix_mul_action_eq_comp_apply, sub_eq_zero] at this
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, matrix_action_from_blocks, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action,
    arithmetic_action_neg_1, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change arithmeticAction_1 A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + arithmeticAction_1 A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change arithmeticAction_1 A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem subspace_map_comparison (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : rational_matrix_height_bound g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rational_matrix_weight_1 S' t' ≤ d.rational_matrix_weight_1 S t + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := generated_sublattice_combine (generated_sublattice_inf_kernel hS t) hS'
  have plus := d.matrix_weight_from_cols hS hS' t t' h₃.le
  have h_loc_5882 := rational_weight_from_cols_sub d hS hS' t t' h₃.ge
  have cut := matrix_size_le_reciprocal_bound d (generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * finite_polynomial_system_estimate (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := matrix_weight_composition d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := finite_polynomial_system_estimate (-g)) fun x hx => by
    have h₀ := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2)
    rw [snd, arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add] at h₀
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, one_matrix_action, matrix_action_from_blocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have prime_degree_bounds_map_cast_int_matrix := rational_matrix_weight_le d hK (g := finite_polynomial_system_estimate (-g)) (s := finite_polynomial_system_estimate g)
    (by simp [fromBlocks_multiply])
    (height_bound_from_blocks rational_height_identity (fun k i => by simpa using hg k i) zero_matrix_height_le_one rational_height_identity)
  rw [snd, rational_matrix_weight_projection_zero d (generated_sublattice_inf_kernel hS t) hS', matrix_kernel_intersection_bound h₁ h₂] at mul
  rw [Fintype.card_sum] at prime_degree_bounds_map_cast_int_matrix
  linarith

theorem compare_compatible_matrix_images (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : rational_matrix_height_bound g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rational_matrix_weight_1 S' t' ≤ d.rational_matrix_weight_1 S t + Fin_101.eta_100 (M := A.M) (S.map t) * Real.log N +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, h_loc_6434, hgx⟩ := exists_rat_matrix_height_bound hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := subspace_map_comparison d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (rational_matrix_height_bound_mono (matrix_height_bound_smul hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((map_smul_le _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [map_unit_smul hx.ne'.isUnit, h₃])
  rw [d.rational_weight_bound hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' h_loc_6434) (Fin_101.subspace_measure_nonneg_1 (M := A.M) (S.map t))
  have := reciprocal_integral_bound_nonneg (Fintype.card ι + Fintype.card ι')
  linarith

theorem exi_200 (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rational_matrix_weight_1 S t₁ + d.rational_matrix_weight_1 S' t₂ - scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') ≤
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := generated_sublattice_inf_kernel hS' t₂
  have exists_theta_mem_mul_with_smul_identity : (is_big_o_finset_sum S S').map (fromBlocks t₁ t₃ 0 t₂) = is_big_o_finset_sum ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨subfield_condition_top _, subfield_condition_top _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ subfield_condition_top _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arithmeticAction_1 A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ subfield_condition_top _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [matrix_action_from_blocks, zero_matrix_action, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, sum_elim_restrict]
  have exists_det_difference_representation : is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥) :=
    ext_apply_of_mem fun x => by
      simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, arithmetic_action_from_cols, zero_matrix_action, zero_add, and_assoc]
  have top : d.rational_matrix_weight_1 (is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← rational_weight_from_rows_zero d (κ' := κ') (generated_sublattice_combine hS hK) (fromCols t₁ t₃)]
    refine d.matrix_weight_congr (generated_sublattice_combine hS hK) fun x hx => ?_
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, matrix_action_from_blocks, arithmetic_action_from_rows, arithmetic_action_from_cols, zero_matrix_action, zero_matrix_action,
      mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (mem_sum_index_submodule_iff.1 hx).2.2), add_zero, sub_self]
  have mul := d.rational_matrix_weight_comp (generated_sublattice_combine hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matrix_weight_from_cols hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := projection_weight_le d (generated_sublattice_inf_kernel (generated_sublattice_combine hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [exists_det_difference_representation, top, exists_theta_mem_mul_with_smul_identity, rational_matrix_weight_projection_zero d generated_sublattice_top_1 generated_sublattice_top_1, rational_weight_from_cols_zero d hS hS'] at mul
  linarith

theorem matrix_subobject_intersection [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥).map (exists_rational_shift_diagonal ι ι' x) =
      is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * exists_rational_shift_diagonal ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← matrix_pullback_comp, map_inf_comap, map_sum_index_block_diagonal, map_unit_smul hx.isUnit, int_102.Sub.map_one_1,
    int_102.Sub.map_one_1]

theorem scaled_from_cols_weight_le (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t (x • t')) ≤ d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') +
      Fin_101.eta_100 S' * Real.log |(x : ℝ)| + scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') (fromCols t t')
  have plus := d.matrix_weight_from_cols hS hS' t t' h
  have h_loc_6921 := d.matrix_weight_from_cols hS hS' t (x • t') ((map_smul_le _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * exists_rational_shift_diagonal ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := matrix_weight_composition d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := exists_rational_shift_diagonal ι ι' x⁻¹) fun y hy => by
    have h₀ := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hy.2)
    rw [snd, matrix_action_smul, arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, one_matrix_action, matrix_action_from_blocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := matrix_subobject_intersection (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have prime_degree_bounds_map_cast_int_matrix := rational_matrix_weight_le d hK (g := exists_rational_shift_diagonal ι ι' x⁻¹) (s := exists_rational_shift_diagonal ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (height_bound_from_blocks rational_height_identity zero_matrix_height_le_one zero_matrix_height_le_one (rational_matrix_height_bound_mono (matrix_height_bound_smul rational_height_identity _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have multiplier_le_cubic : Fin_101.eta_100 (M := A.M) ((is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ Fin_101.eta_100 S' := Fin_101.ratio_multiplier_mono <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right multiplier_le_cubic (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.rational_weight_bound hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at prime_degree_bounds_map_cast_int_matrix
  linarith

theorem log_weight_scalar_bound [DecidableEq ι] [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {x : ℚ} (hx : x ≠ 0) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (exists_rational_shift_diagonal ι ι' x) =
      Fin_101.eta_100 S' * Real.log |(x : ℝ)| := by
  rw [d.matrix_weight_block_diagonal_1 hS hS', d.rational_weight_bound hS' _ hx, d.matrix_log_one hS, d.matrix_log_one hS', int_102.Sub.map_one_1, zero_add, zero_add]

theorem generated_sublattice_inf_matrix [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t (x • t')) +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have exists_int_of_linear_tests := d.rational_matrix_weight_comp (generated_sublattice_combine hS hS') (fromCols t t') (exists_rational_shift_diagonal ι ι' x)
  have exists_universal_relation_matrix := d.rational_matrix_weight_comp (generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (exists_rational_shift_diagonal ι ι' x)
  have exists_det_difference_representation : (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥) ⊓
      int_102.Sub.exi_108 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = is_big_o_finset_sum ⊥ (S' ⊓ int_102.Sub.exi_108 t' ⊥) :=
    ext_apply_of_mem fun y => by
      simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, add_zero, matrix_action_smul]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at exists_int_of_linear_tests exists_universal_relation_matrix
  rw [map_sum_index_block_diagonal, map_unit_smul hx.isUnit, int_102.Sub.map_one_1, int_102.Sub.map_one_1, log_weight_scalar_bound d hS hS' hx] at exists_int_of_linear_tests
  rw [exists_det_difference_representation, matrix_subobject_intersection t t' hx, log_weight_scalar_bound d generated_sublattice_bot_1 (generated_sublattice_inf_kernel hS' t') hx] at exists_universal_relation_matrix
  rw [Fin_101.weight_eq_map_add_inf_ker t' S'] at exists_int_of_linear_tests
  linarith

end PrimeMatrixFamilies
end Ari_102
