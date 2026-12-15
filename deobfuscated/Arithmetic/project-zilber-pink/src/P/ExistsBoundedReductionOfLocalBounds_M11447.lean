import P.DistLeOfRareResidueError_M15767
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.CompatibleRealComplexCoordinates
variable {g r N : ℕ}

abbrev matrix_family_bilinear_form (g r : ℕ) : power_series_order_ideal g → power_series_order_ideal (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem injective_matrix_family_form : Function.Injective (matrix_family_bilinear_form g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem matrix_index_avoids_shifted_indices (i : power_series_order_ideal g) (j : Fin r) : matrix_family_bilinear_form g r i ≠ .inl (Fin.natAdd g j) ∧ matrix_family_bilinear_form g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem sum_index_cases (x : power_series_order_ideal (g + r)) : (∃ i, x = matrix_family_bilinear_form g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem conjugate_cocharacter_apply (c : ℂ) {a : IntegralLieBracketBasis (g + r)} (e : exists_bounded_conjugate_cocharacter a = 0) : exists_bounded_conjugate_cocharacter (c • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem rational_period_restrict_coordinates (T : WittCoordinateLift (g + r)) {a : IntegralLieBracketBasis (g + r)} (e : exists_bounded_conjugate_cocharacter a = 0) (N : ℚ) : period_series_value T ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) =
    exists_rational_intertwiner_of_weight_vanishing (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((coordinate_components_invariant_1 a i : ℤ) : ℚ) / N := by
  rw [transform_div_nat, series_value_eq_restricted_transform _ (conjugate_cocharacter_apply _ e)]; rfl
theorem period_series_shift_single (T : WittCoordinateLift (g + r)) (c : ℂ) (a : IntegralLieBracketBasis (g + r)) (j : Fin r) : period_series_value T (c • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * map_aeval_eq_zero_of_ker_le (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * period_series_value T (c • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
  rw [map_add, smul_add, period_series_transform T _ (n := 0) ?_ (conjugate_cocharacter_apply _ (a := Pi.single _ 1) (funext fun i => by simp)), separator_smul_left, separator_smul_right,
    adjoint_separator_eq_linearized_chart, show exists_combined_theta_data (0 : IntegralLieBracketBasis g) = 0 by simp [exists_combined_theta_data], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [int_family_apply, (matrix_index_avoids_shifted_indices i j).1]
theorem period_series_eq_of_congruence (T : WittCoordinateLift (g + r)) (h0 : 0 < N) {a b : IntegralLieBracketBasis (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : exists_bounded_conjugate_cocharacter a = exists_bounded_conjugate_cocharacter b) :
    period_series_value T ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = period_series_value T ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : exists_bounded_conjugate_cocharacter n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, complex_map_nsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, complex_map_nsmul,
    period_series_transform T _ (n := (2 * N : ℤ) • coordinate_components_invariant_1 n) ?_ (conjugate_cocharacter_apply _ m0), separator_smul_right, separator_smul_left, adjoint_separator_eq_linearized_chart,
    ex_eq_of_sub_even (b := 0) (2 * N ^ 2 * exists_combined_theta_data (coordinate_components_invariant_1 n) + map_aeval_eq_zero_of_ker_le n b), ex_zero_2, one_mul]
  · simp only [exists_combined_theta_data, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (complex_map_nsmul _ _).symm
section
variable {A : upper_half_plane_relation (g + r) ℤ}
theorem cocharacter_invariant_mul_vec (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : IntegralLieBracketBasis (g + r)) :
    exists_bounded_conjugate_cocharacter (A *ᵥ y) = exists_bounded_conjugate_cocharacter y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem restrict_mul_vec_eq_submatrix_mul_vec {y : IntegralLieBracketBasis (g + r)} (h1 : loc_100 y = 0) (h2 : exists_bounded_conjugate_cocharacter y = 0) : coordinate_components_invariant_1 (A *ᵥ y) = A.submatrix (matrix_family_bilinear_form g r) (matrix_family_bilinear_form g r) *ᵥ coordinate_components_invariant_1 y :=
  funext fun i => (Fintype.sum_of_injective _ injective_matrix_family_form _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := sum_index_cases x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem dual_row_of_fixed_basis_vector {G : ℕ} (γ : GermExpressionBound G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def column_condition (N : ℕ) (A : upper_half_plane_relation (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem homogeneous_gradient_estimate {s : ℤ} (h1 : congruent_at_prime N (A.submatrix (matrix_family_bilinear_form g r) (matrix_family_bilinear_form g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : congruent_at_prime N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : column_condition N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_index_cases x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := sum_index_cases i
    · exact (submatrix_one _ injective_matrix_family_form).symm.subst (motive := congruent_at_prime N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (matrix_family_bilinear_form g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (matrix_index_avoids_shifted_indices x i).2, one_apply_ne (matrix_index_avoids_shifted_indices x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem column_condition.exi_110 (h : column_condition N A) {y : IntegralLieBracketBasis (g + r)} (e : loc_100 y = 0) (i : power_series_order_ideal (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem column_condition.mul (h : column_condition N A) (B : upper_half_plane_relation (g + r) ℤ) (i : power_series_order_ideal (g + r)) {x : power_series_order_ideal (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem arithmetic_action_neg_1 (A : upper_half_plane_relation g ℤ) (T : WittCoordinateLift g) : arithmeticAction_1 (-A) T = arithmeticAction_1 A T := by
  have e : ∀ f : Fin g → power_series_order_ideal g, (com_124 (-A)).submatrix f .inl * T + (com_124 (-A)).submatrix f .inr =
      ((com_124 A).submatrix f .inl * T + (com_124 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : WittCoordinateLift g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem neg_congruent_one_of_congruent_neg_one {A : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A (-1)) : congruent_at_prime N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem dvd_sub_one_of_exponential_eq (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := exp_ad_and_neg_eq e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem smul_congruent_self {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : upper_half_plane_relation g ℤ) : congruent_at_prime N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem scalar_block_congruent_one {k : ℤ} (h : (N : ℤ) ∣ k - 1) : congruent_at_prime N (fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end is_admissible_matrix.CompatibleRealComplexCoordinates
