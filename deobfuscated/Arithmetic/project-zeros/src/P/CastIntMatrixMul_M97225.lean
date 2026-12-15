module

public import P.BlockSubobject_M00675
public import P.LocalLiftingMulAddKernel_M66627

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem torsion_composition {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ int_102.Sub.exi_108 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have wed_100 := d.rational_matrix_weight_comp hS t' t
  have hc : int_102.Sub.exi_108 (t' * t) (⊥ : A.M.Sub μ) = int_102.Sub.exi_108 t (int_102.Sub.exi_108 t' ⊥) :=
    (int_102.Sub.matrix_pullback_comp t' t ⊥).symm
  have hle : int_102.Sub.exi_108 t (⊥ : A.M.Sub κ) ≤ int_102.Sub.exi_108 (t' * t) ⊥ := by
    rw [hc]; exact int_102.Sub.monotone_setoid_comap t bot_le
  have exists_det_difference_representation : S ⊓ int_102.Sub.exi_108 (t' * t) ⊥ ⊓ int_102.Sub.exi_108 t ⊥ = S ⊓ int_102.Sub.exi_108 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have is_unit_of_matrix_base_change : (S ⊓ int_102.Sub.exi_108 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ int_102.Sub.exi_108 t' ⊥ := by
    rw [hc, int_102.Sub.map_inf_comap]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (int_102.Sub.ring_map_comp_compatible t' t S).symm
  simp only [tor, exists_det_difference_representation, is_unit_of_matrix_base_change, hmm]
  linarith

theorem tor_cast_int_matrix {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    tor d S (cast_int_matrix ℚ t) = A.local_component_lifting t S := by
  simp only [tor, d.density_cast_int_matrix hS, SubspaceDegree.compact_chart_density_gluing, DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix]
  ring

theorem ValuationUnitChart.local_component_lifting_nonneg_1 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.local_component_lifting t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem torsion_nonneg {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (cast_int_matrix ℚ t) := by
  rw [tor_cast_int_matrix d hS]
  exact ValuationUnitChart.local_component_lifting_nonneg_1 t S

theorem ValuationUnitChart.cast_int_matrix_sub (s t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s - t) = cast_int_matrix ℚ s - cast_int_matrix ℚ t := by
  ext i j
  simp [cast_int_matrix]

theorem ValuationUnitChart.cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem ValuationUnitChart.cast_int_matrix_mul (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix ℚ (u * t) = cast_int_matrix ℚ u * cast_int_matrix ℚ t := by
  ext i j
  simp [cast_int_matrix, Matrix.mul_apply]

theorem ValuationUnitChart.arithmetic_action_cast_mul [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ u) (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x) = x := by
  have h2 := int_102.Sub.mem_matrix_preimage_iff.mp ((int_102.Sub.le_iff_pointwise.mp h) hx)
  rw [ValuationUnitChart.cast_int_matrix_sub, ValuationUnitChart.cast_int_matrix_one_1, Ari_102.matrix_action_sub, Ari_102.one_matrix_action, ValuationUnitChart.cast_int_matrix_mul, Ari_102.matrix_mul_action_eq_comp_apply] at h2
  simp only [int_102.Sub.bot_val, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem ValuationUnitChart.matrix_product_image_eq_bot [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ (u * t - 1)) ⊥) :
    DenseRationalPlaceSystem.local_bound_matrix_image (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.inf_val, Submodule.mem_inf] at hx
  have h1 := int_102.Sub.mem_matrix_preimage_iff.mp hx.2
  rw [ValuationUnitChart.cast_int_matrix_mul, Ari_102.matrix_mul_action_eq_comp_apply, ValuationUnitChart.arithmetic_action_cast_mul t u h hx.1] at h1
  simpa only [int_102.Sub.bot_val] using h1

theorem ValuationUnitChart.iterated_matrix_image_eq_bot [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ (u * t - 1)) ⊥) :
    DenseRationalPlaceSystem.local_bound_matrix_image u (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  rw [int_102.Sub.inf_val, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy.1
  have h1 := int_102.Sub.mem_matrix_preimage_iff.mp hy.2
  rw [ValuationUnitChart.arithmetic_action_cast_mul t u h hx] at h1
  simp only [int_102.Sub.bot_val, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem local_lifting_eq_zero_pair [DecidableEq ι] {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ (u * t - 1)) ⊥) :
    A.local_component_lifting t S = 0 ∧ A.local_component_lifting u (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) = 0 := by
  have hl : ∀ ℓ, A.local_matrix_error ℓ u (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) = 0 ∧ A.local_matrix_error ℓ t S = 0 := by
    intro ℓ
    have hm := DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ u t S
    rw [has_hilbert_growth.local_matrix_error_congr ℓ (t' := 1) (by rw [← ValuationUnitChart.cast_int_matrix_sub]; exact h),
      DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S, ValuationUnitChart.matrix_product_image_eq_bot t u h,
      ValuationUnitChart.iterated_matrix_image_eq_bot t u h, DenseRationalPlaceSystem.local_image_bot,
      (A.pl ℓ).T.ree_100 bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨has_hilbert_growth.local_lifting_eq_zero_of_errors_zero fun ℓ => (hl ℓ).2, has_hilbert_growth.local_lifting_eq_zero_of_errors_zero fun ℓ => (hl ℓ).1⟩

theorem local_lift_block_vanishes [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.GeneratedSublattice S)
    (hS' : A.GeneratedSublattice S') (t' : Matrix ι κ ℤ) (h : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t' S' ≤ S) :
    A.local_component_lifting (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (is_big_o_finset_sum S S') = 0 := by
  classical
  have h_loc_2541 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (1 : Matrix ι ι ℤ) S = S := by
    simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, ValuationUnitChart.cast_int_matrix_one_1, int_102.Sub.map_one_1]
  apply has_hilbert_growth.local_lifting_eq_zero_of_errors_zero
  intro ℓ
  have hp := has_hilbert_growth.local_matrix_error_block_bound ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [h_loc_2541]; exact h)
  rw [DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
