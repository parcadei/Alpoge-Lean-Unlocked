module
public import P.PeriodTransformEntry_M37897
public import P.ThetaCharacteristicTransformCondition_M55436
public import P.TorusApproximationOfLinearMaps_M92482

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem period_transform_symmetric {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (period_matrix_first_pivot_transform τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [period_matrix_first_pivot_transform, hj, hτ.apply 0 j]
  · simp [period_matrix_first_pivot_transform, hi, hτ.apply 0 i]
  · simp only [period_matrix_first_pivot_transform, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem siegel_entry_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem siegel_period_transform {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 (period_matrix_first_pivot_transform τ) := by
  rw [← symplectic_factor_eq_period_transform (siegel_entry_ne_zero hτ)]
  exact siegel_symplectic_action period_transform_matrix_mem_symplectic_group hτ

private theorem period_matrix_value_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) :
    period_matrix_value τ ≠ 0 := by
  rw [period_matrix_value, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (siegel_entry_ne_zero hτ))

private theorem reflected_matrix_entry {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    period_matrix_first_pivot_transform (period_matrix_first_pivot_transform τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [period_matrix_first_pivot_transform]
  · simp [period_matrix_first_pivot_transform, hj]
    field_simp
  · simp [period_matrix_first_pivot_transform, hi]
    field_simp
  · simp [period_matrix_first_pivot_transform, hi, hj]
    field_simp
    ring

private theorem period_transform_fourfold {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform τ))) = τ := by
  rw [reflected_matrix_entry h, reflected_matrix_entry (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem residue_character_pow_eq_neg_i {M : ℕ} (hM : M ≠ 0) : residue_character_component M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [residue_character_component, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem period_factor_sq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    period_matrix_value τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [period_matrix_value, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem inv_entry_eq_period_factor_sq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * period_matrix_value τ ^ 2 := by
  rw [period_factor_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem det_period_linear_map (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => period_coordinate_transform_1 τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [period_coordinate_transform_1, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [period_coordinate_transform_1, Pi.single_apply, hji, Ne.symm hi]

theorem exists_period_matrix_transform {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : SmoothDomainSurjection (g + 1) M, ∀ τ, Γ.act τ = period_matrix_first_pivot_transform τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := theta_transform_and_partial_derivatives (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (period_matrix_first_pivot_transform τ).IsSymm :=
    fun τ hτ => period_transform_symmetric hτ
  refine ⟨{
    map := weighted_matrix_action period_matrix_first_pivot_transform period_matrix_value
    contDiffOn := cont_diff_on_weighted_matrix_action
    mapsTo := fun x hx => by
      show Siegel_1 (matrix_of_coordinates (weighted_matrix_action period_matrix_first_pivot_transform period_matrix_value x))
      rw [matrix_of_weighted_action hsymm]
      exact siegel_period_transform hx
    surjOn := fun y hy => by
      have hy' : Siegel_1 (matrix_of_coordinates y) := hy
      have hσ : Siegel_1 (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (matrix_of_coordinates y)))) :=
        siegel_period_transform (siegel_period_transform (siegel_period_transform hy'))
      obtain ⟨x, h_loc_17434, hxn⟩ := exists_siegel_lift_with_value hσ
        (y none / period_matrix_value (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (period_matrix_first_pivot_transform (matrix_of_coordinates y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [weighted_action_none, h_loc_17434, hxn, div_mul_cancel₀ _ (period_matrix_value_ne_zero hσ)]
      | some p =>
        have hm : matrix_of_coordinates (weighted_matrix_action period_matrix_first_pivot_transform period_matrix_value x.1) = matrix_of_coordinates y := by
          rw [matrix_of_weighted_action hsymm, h_loc_17434, period_transform_fourfold (siegel_entry_ne_zero hy')]
        exact congrFun (symmetric_matrix_of_upper_injective hm) p
    act := period_matrix_first_pivot_transform
    factor := period_matrix_value
    matrix_symmetry := fun x => matrix_of_weighted_action hsymm _ x.1
    map_none := fun x => weighted_action_none _ _ x.1
    scalar_ne_zero_of_coord_ne_zero := fun _ hτ => period_matrix_value_ne_zero hτ
    perm := rank_condition_perm M
    prod_equiv_1 := rank_condition_perm 2
    exponent := e
    det_cases_1 := 6 * M ^ 2 * (g + 2)
    determinant_correction_eq := 6 * M ^ 2
    indexed_residue_compatibility := fun _ _ h => theta_characteristic_transform_condition h4 h
    coordinate_compatibility := fun _ _ h => transformed_characteristics_compatible h2 h
    theta_value_eq_phase_mul := fun τ hτ a => by
      rw [theta_value_at_level, theta_value_at_level, theta_value_eq_zero_shift, theta_value_eq_zero_shift]
      exact (he τ hτ a).1
    matrix_relation_of_row_factorization := fun τ hτ E => ?_
    pointwise_residue_condition := fun x => by
      rw [det_fderiv_weighted_action, pow_mul, residue_character_pow_eq_neg_i hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => theta_partial_derivative {k} M (period_matrix_first_pivot_transform τ) 0 (rank_condition_perm M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => period_coordinate_transform_1 τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (E i)) =
      Matrix.of fun i j => (residue_character_component M ^ e (E i) * period_matrix_value τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have height_bound_prod : ∏ i, (residue_character_component M ^ e (E i) * period_matrix_value τ) =
      residue_character_component M ^ (∑ i, e (E i)) * period_matrix_value τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = theta_matrix_value M (period_matrix_first_pivot_transform τ) (rank_condition_perm M ∘ E) := rfl
  rw [theta_matrix_value, hrows, det_mul_column, height_bound_prod, det_mul, det_transpose, ← hG,
    det_period_linear_map, inv_entry_eq_period_factor_sq, ← residue_character_pow_eq_neg_i hM.ne']
  ring

end w_arith.AbelianHeights_1
