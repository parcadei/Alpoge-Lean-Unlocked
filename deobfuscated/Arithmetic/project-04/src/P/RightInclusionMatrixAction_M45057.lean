module

public import P.OneMatrixAction_M05666

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ShrinkingBallSystem
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [binary_map_apply_eq_sum, left_projection_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (z : κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [binary_map_apply_eq_sum, inr_matrix]

theorem transpose_inr_mul_inr [DecidableEq κ] : (inr_matrix ι κ).transpose * inr_matrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inr_matrix, Matrix.one_apply, eq_comm]

theorem left_projection_image_eq (S : A.M.Sub (ι ⊕ κ)) : local_bound_matrix_image (left_projection_matrix ι κ) S = prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) (flat S) := by
  refine subobject_ext fun x => ?_
  simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map, projection_action_eq_comp_inl, right_inclusion_matrix_action]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem inr_image_injective {T T' : A.M.Sub κ} (h : prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) T = prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) T') : T = T' := by
  classical
  have := congrArg (prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ).transpose) h
  rwa [auxiliary_space_mul, auxiliary_space_mul, transpose_inr_mul_inr, prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_one_1, map_one_1, map_one_1] at this

theorem flat_multiplier_bound (S : A.M.Sub (ι ⊕ κ)) : Fin_101.eta_100 S = Fin_101.eta_100 (height_bound_of_log_estimate S) + Fin_101.eta_100 (flat S) := by
  classical
  have hs : cast_int_matrix ℚ (inr_matrix ι κ).transpose * cast_int_matrix ℚ (inr_matrix ι κ) = 1 := by
    rw [← cast_int_matrix_mul, transpose_inr_mul_inr, cast_int_matrix_one_1]
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (left_projection_matrix ι κ)) S, ← bounded_ratio_of_right_inverse hs (flat S)]
  exact congrArg (_ + Fin_101.eta_100 ·) (left_projection_image_eq S)

theorem image_comap_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S) = prime_degree_bounds_map_cast_int_matrix t (local_bound_matrix_image (s * t) S) := by
  refine subobject_ext fun z => ?_
  simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map, cast_int_matrix_mul, matrix_mul_action_eq_comp_apply]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section h_arg_14382
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : left_projection_matrix ι κ' * p = left_projection_matrix ι κ) (h₂ : p * inr_matrix ι κ = inr_matrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem log_height_auxiliary_space : height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p S) = height_bound_of_log_estimate S := by
  rw [height_bound_of_log_estimate, ← prime_degree_bounds_map_cast_int_matrix, auxiliary_space_mul, h₁]

include h₂

theorem flat_auxiliary_space : flat (prime_degree_bounds_map_cast_int_matrix p S) = prime_degree_bounds_map_cast_int_matrix q (flat S) := by
  apply inr_image_injective (ι := ι)
  rw [← left_projection_image_eq, image_comap_mul, h₁, left_projection_image_eq, auxiliary_space_mul, auxiliary_space_mul, h₂]

theorem flat_image_ratio_bound :
    Fin_101.eta_100 S - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix p S) = Fin_101.eta_100 (flat S) - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix q (flat S)) := by
  rw [flat_multiplier_bound S, flat_multiplier_bound (prime_degree_bounds_map_cast_int_matrix p S), log_height_auxiliary_space h₁, flat_auxiliary_space h₁ h₂]
  ring

theorem local_error_left_projection (ℓ : Nat.Primes) :
    A.local_matrix_error ℓ (left_projection_matrix ι κ) S + A.local_matrix_error ℓ q (flat S) ≤ A.local_matrix_error ℓ (left_projection_matrix ι κ') (prime_degree_bounds_map_cast_int_matrix p S) + A.local_matrix_error ℓ p S := by
  classical
  rw [← auxiliary_space_error_bound, h₁, left_projection_image_eq, left_projection_image_eq, flat_auxiliary_space h₁ h₂, map_split_matrix_image ℓ transpose_inr_mul_inr,
    map_split_matrix_image ℓ transpose_inr_mul_inr, ring_map_comp_compatible, h₂, ← ring_map_comp_compatible]
  exact add_le_add_right (rel_le_map_of_left_inverse _ transpose_inr_mul_inr _ _) _

theorem measure_left_projection :
    A.matrix_subspace_measure (left_projection_matrix ι κ) S + A.matrix_subspace_measure q (flat S) ≤ A.matrix_subspace_measure (left_projection_matrix ι κ') (prime_degree_bounds_map_cast_int_matrix p S) + A.matrix_subspace_measure p S :=
  prime_log_tsum_le (local_error_left_projection h₁ h₂ S)

end h_arg_14382

def option_sum_equiv (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem left_projection_mul_augmented_row (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    left_projection_matrix ι κ' * augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v) = left_projection_matrix ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, left_projection_matrix, augmented_row_matrix, option_sum_equiv, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, left_projection_matrix, augmented_row_matrix, option_sum_equiv]

theorem augmented_row_mul_inr (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v) * inr_matrix ι κ = inr_matrix ι κ' * augmented_row_matrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, inr_matrix, augmented_row_matrix, option_sum_equiv]

theorem exists_log_bound_of_flat {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.LogBoundInduction κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.LogBoundInduction ι (height_bound_of_log_estimate S) a c X y) :
    ∃ X'', X' + A.matrix_subspace_measure (left_projection_matrix ι κ) S + X ≤ X'' ∧
      A.LogBoundInduction (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : left_projection_matrix ι κ = reindexing_matrix ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [left_projection_matrix, reindexing_matrix, hi]
      · exact isEmptyElim k
    obtain ⟨h0, h_loc_22908⟩ := log_bound_induction_reindex (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_loc_22908 using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' wed_100 _ ih =>
    subst hT
    have h₁ := left_projection_mul_augmented_row (ι := ι) e v
    have h₂ := augmented_row_mul_inr (ι := ι) e v
    obtain ⟨X₁, hX, h_loc_22908⟩ := ih (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v)) S) (flat_auxiliary_space h₁ h₂ S).symm
      (by rwa [log_height_auxiliary_space h₁])
    have exists_square_parameter_configuration := LogBoundInduction.step (option_sum_equiv ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact wed_100 k hj)
      (by convert h_loc_22908 using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.matrix_subspace_measure (augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.matrix_subspace_measure (augmented_row_matrix e v) (flat S) + X' + A.matrix_subspace_measure (left_projection_matrix ι κ) S + X
          = A.matrix_subspace_measure (left_projection_matrix ι κ) S + A.matrix_subspace_measure (augmented_row_matrix e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (measure_left_projection h₁ h₂ S) _
        _ = A.matrix_subspace_measure (augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v)) S +
            (X' + A.matrix_subspace_measure (left_projection_matrix ι κ') (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [flat_image_ratio_bound h₁ h₂] at exists_square_parameter_configuration
      convert exists_square_parameter_configuration using 1
      simp only [option_sum_equiv, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end ShrinkingBallSystem
end Ari_102
