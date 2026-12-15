module

public import P.MemCoordinateProductIff_M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixFamilies
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev finite_polynomial_system_estimate {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev exists_rational_shift_diagonal (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem polynomial_estimate_mul_neg [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    finite_polynomial_system_estimate g * finite_polynomial_system_estimate (-g) = 1 := by
  simp [finite_polynomial_system_estimate, fromBlocks_multiply, ← fromBlocks_one]

private theorem diagonal_mul_inv [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    exists_rational_shift_diagonal ι ι' x * exists_rational_shift_diagonal ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem from_cols_mul_shift_diagonal [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * exists_rational_shift_diagonal ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem map_subspace_diagonal [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (is_big_o_finset_sum S S').map (exists_rational_shift_diagonal ι ι' x) = is_big_o_finset_sum S S' := by
  rw [int_102.Sub.map_sum_index_block_diagonal, map_unit_smul hx.isUnit, int_102.Sub.map_one_1, int_102.Sub.map_one_1]

theorem matrix_kernel_intersection_bound [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥) :
    (is_big_o_finset_sum (S ⊓ int_102.Sub.exi_108 t ⊥) S').map (finite_polynomial_system_estimate (-g)) =
      is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, arithmeticAction_1 A.M.W g v ∈ S.1 := fun v wed_100 => h₁ ⟨v, wed_100, rfl⟩
  have ht : ∀ v ∈ S'.1, arithmeticAction_1 A.M.W t' v = arithmeticAction_1 A.M.W t (arithmeticAction_1 A.M.W g v) := fun v wed_100 => by
    have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (h₂ wed_100))
    rwa [matrix_action_sub, matrix_mul_action_eq_comp_apply, sub_eq_zero] at this
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (by simpa using polynomial_estimate_mul_neg (-g)) (polynomial_estimate_mul_neg g)]
  refine ext_apply_of_mem fun z => ?_
  simp only [mem_matrix_preimage_iff, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, matrix_action_from_blocks, arithmetic_action_from_cols, one_matrix_action,
    zero_matrix_action, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, wed_100⟩
    have h := S.1.sub_mem hu (hg _ wed_100)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, wed_100⟩, by rwa [ht _ wed_100, ← map_add]⟩
  · rintro ⟨⟨hu, wed_100⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ wed_100), by rwa [map_add, ← ht _ wed_100]⟩, wed_100⟩

theorem subspace_map_comparison (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : rational_matrix_height_bound g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rational_matrix_weight_1 S' t' ≤ d.rational_matrix_weight_1 S t + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := generated_sublattice_inf_kernel hS t
  have h_loc_20812 := generated_sublattice_combine hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * finite_polynomial_system_estimate (-g) = fromCols 0 1 := by
    simp [finite_polynomial_system_estimate, fromCols_mul_fromBlocks]
  have hfix := matrix_weight_composition d h_loc_20812 (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := finite_polynomial_system_estimate (-g)) (by
      rw [hp]
      intro z hz
      rw [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, zero_matrix_action, zero_add, one_matrix_action] at hz
      rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, one_matrix_action, matrix_action_from_blocks, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, matrix_kernel_intersection_bound h₁ h₂, rational_matrix_weight_projection_zero d hK hS'] at hfix
  have h_loc_2541 := rational_matrix_weight_le d h_loc_20812 (polynomial_estimate_mul_neg g)
    (height_bound_from_blocks rational_height_identity (fun k i => by simpa using hg k i) zero_matrix_height_le_one rational_height_identity)
  have h_loc_6181 := d.matrix_weight_from_cols hS hS' t t' h₃.le
  have h_loc_2290 := rational_weight_from_cols_sub d hS hS' t t' h₃.ge
  have hfst := matrix_size_le_reciprocal_bound d (generated_sublattice_inf_kernel (generated_sublattice_combine hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at h_loc_2541
  linarith

theorem compare_compatible_matrix_images (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : rational_matrix_height_bound g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rational_matrix_weight_1 S' t' ≤ d.rational_matrix_weight_1 S t + Fin_101.eta_100 (M := A.M) (S.map t) * Real.log N +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, h_loc_6434, hgx⟩ := exists_rat_matrix_height_bound hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : rational_matrix_height_bound (x⁻¹ • g) 1 := rational_matrix_height_bound_mono (matrix_height_bound_smul hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := subspace_map_comparison d hS hS' (t := x • t) hg₁
    (by rwa [map_unit_smul (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [map_unit_smul hx0.ne'.isUnit])
  rw [d.rational_weight_bound hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR h_loc_6434) (Fin_101.subspace_measure_nonneg_1 (M := A.M) (S.map t))
  linarith [reciprocal_integral_bound_nonneg (Fintype.card ι + Fintype.card ι')]

theorem exi_200 (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rational_matrix_weight_1 S t₁ + d.rational_matrix_weight_1 S' t₂ - scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') ≤
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := generated_sublattice_inf_kernel hS' t₂
  have hSK := generated_sublattice_combine hS hK₂
  have exists_det_difference_representation : is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥) := ext_apply_of_mem fun x => by
    simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, arithmetic_action_from_cols, zero_matrix_action, zero_add, and_assoc]
  have h_le_169 : (is_big_o_finset_sum S S').map (fromBlocks t₁ t₃ 0 t₂) = is_big_o_finset_sum (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine ext_apply_of_mem fun y => ⟨fun _ => ⟨subfield_condition_top _, subfield_condition_top _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, antilinear_part_eq⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact subfield_condition_top _
    obtain ⟨a, ha, complex_linear_part_basis⟩ : (fun k => y (.inl k)) - arithmeticAction_1 A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact subfield_condition_top _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [matrix_action_from_blocks, zero_matrix_action, complex_linear_part_basis, antilinear_part_eq]
  have hmul := d.rational_matrix_weight_comp (generated_sublattice_combine hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [rational_weight_from_cols_zero d hS hS', exists_det_difference_representation, h_le_169, rational_matrix_weight_projection_zero d generated_sublattice_top_1 generated_sublattice_top_1] at hmul
  have hcong : d.rational_matrix_weight_1 (is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum S (S' ⊓ int_102.Sub.exi_108 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.matrix_weight_congr hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      rational_weight_from_rows_zero d hSK]
    intro z hz
    rw [mem_sum_index_submodule_iff, mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables] at hz
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, matrix_action_from_blocks, arithmetic_action_from_rows, arithmetic_action_from_cols]
    funext k
    cases k <;> simp [zero_matrix_action, hz.2.2]
  have h_loc_6181 := d.matrix_weight_from_cols hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := projection_weight_le d (generated_sublattice_inf_kernel hSK (fromCols t₁ t₃))
  linarith

theorem matrix_subobject_intersection [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥).map (exists_rational_shift_diagonal ι ι' x) =
      is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥ := by
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (diagonal_mul_inv hx) (by simpa using diagonal_mul_inv (inv_ne_zero hx))]
  refine ext_apply_of_mem fun z => ?_
  simp only [mem_matrix_preimage_iff, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, matrix_action_from_blocks, arithmetic_action_from_cols, one_matrix_action,
    zero_matrix_action, matrix_action_smul, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem scaled_from_cols_weight_le (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t (x • t')) ≤ d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') +
      Fin_101.eta_100 S' * Real.log |(x : ℝ)| + scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := generated_sublattice_combine hS hS'
  have hinv : rational_matrix_height_bound (exists_rational_shift_diagonal ι ι' x⁻¹) 1 := height_bound_from_blocks rational_height_identity zero_matrix_height_le_one zero_matrix_height_le_one
    (rational_matrix_height_bound_mono (matrix_height_bound_smul rational_height_identity x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := generated_sublattice_inf_kernel hX (fromCols t (x • t'))
  have e := d.rational_matrix_weight_comp hK (exists_rational_shift_diagonal ι ι' x⁻¹) (exists_rational_shift_diagonal ι ι' x)
  rw [(by simpa using diagonal_mul_inv (inv_ne_zero hx0) : exists_rational_shift_diagonal ι ι' x⁻¹ * exists_rational_shift_diagonal ι ι' x = 1),
    d.matrix_log_one hK, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, d.matrix_log_eq_zero_of_map_bot generated_sublattice_bot_1 (int_102.Sub.map_bot_1 _)] at e
  have hei_109 := rational_matrix_weight_le d (generated_sublattice_map_2 (exists_rational_shift_diagonal ι ι' x) hK) (diagonal_mul_inv hx0) hinv
  have hmul := d.rational_matrix_weight_comp hX (fromCols t t') (exists_rational_shift_diagonal ι ι' x)
  rw [from_cols_mul_shift_diagonal, map_subspace_diagonal hx0, exists_rational_shift_diagonal, d.matrix_weight_block_diagonal_1 hS hS', d.matrix_log_one hS,
    d.rational_weight_bound hS' _ hx0, d.matrix_log_one hS',
    int_102.Sub.map_one_1, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at hei_109
  linarith

theorem log_weight_scalar_bound [DecidableEq ι] [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {x : ℚ}
    (hx : x ≠ 0) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (exists_rational_shift_diagonal ι ι' x) =
      Fin_101.eta_100 S' * Real.log |(x : ℝ)| := by
  rw [exists_rational_shift_diagonal, d.matrix_weight_block_diagonal_1 hS hS', d.matrix_log_one hS, d.rational_weight_bound hS' _ hx, d.matrix_log_one hS', int_102.Sub.map_one_1,
    zero_add, zero_add]

theorem generated_sublattice_inf_matrix [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t (x • t')) +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (fromCols t t') +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := generated_sublattice_combine hS hS'
  have h1 := d.rational_matrix_weight_comp hX (fromCols t t') (exists_rational_shift_diagonal ι ι' x)
  rw [from_cols_mul_shift_diagonal, map_subspace_diagonal hx, log_weight_scalar_bound d hS hS' hx] at h1
  have exists_det_difference_representation : is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (fromCols t (x • t')) ⊥ ⊓
      int_102.Sub.exi_108 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        is_big_o_finset_sum (⊥ : A.M.Sub ι) (S' ⊓ int_102.Sub.exi_108 t' ⊥) := by
    refine ext_apply_of_mem fun z => ?_
    simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, matrix_action_smul,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, wed_100⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, wed_100, h0⟩
      simp_all
  have h2 := d.rational_matrix_weight_comp (generated_sublattice_inf_kernel hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (exists_rational_shift_diagonal ι ι' x)
  rw [from_cols_mul_shift_diagonal, smul_zero, exists_det_difference_representation, matrix_subobject_intersection t t' hx,
    log_weight_scalar_bound d generated_sublattice_bot_1 (generated_sublattice_inf_kernel hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * Fin_101.weight_eq_map_add_inf_ker (M := A.M) t' S'
end PrimeMatrixFamilies
end Ari_102
