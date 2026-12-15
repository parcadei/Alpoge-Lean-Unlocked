module

public import P.OneMatrixAction_M05666
import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ShrinkingBallSystem
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [binary_map_apply_eq_sum, left_projection_matrix, cast_int_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (z : κ → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [binary_map_apply_eq_sum, inr_matrix, cast_int_matrix]

theorem transpose_inr_mul_inr [DecidableEq κ] : (inr_matrix ι κ).transpose * inr_matrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inr_matrix, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem left_projection_image_eq (S : A.M.Sub (ι ⊕ κ)) : local_bound_matrix_image (left_projection_matrix ι κ) S = prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, Submodule.mem_bot, int_102.Sub.variable_pow_eq_sum_iff_map, projection_action_eq_comp_inl,
    right_inclusion_matrix_action]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [projection_action_eq_comp_inl] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [projection_action_eq_comp_inl]; rfl)⟩

theorem inr_image_injective {T T' : A.M.Sub κ} (h : prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) T = prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ).transpose (prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) T) = T := by
    rw [auxiliary_space_mul, transpose_inr_mul_inr, prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_one_1, int_102.Sub.map_one_1]
  rw [← key T, h, key]

theorem flat_multiplier_bound (S : A.M.Sub (ι ⊕ κ)) :
    Fin_101.eta_100 S = Fin_101.eta_100 (height_bound_of_log_estimate S) + Fin_101.eta_100 (flat S) := by
  classical
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (left_projection_matrix ι κ)) S]
  change _ + Fin_101.eta_100 (local_bound_matrix_image (left_projection_matrix ι κ) S) = _
  rw [left_projection_image_eq, prime_degree_bounds_map_cast_int_matrix, bounded_ratio_of_right_inverse (s := cast_int_matrix ℚ (inr_matrix ι κ).transpose)
    (by rw [← cast_int_matrix_mul, transpose_inr_mul_inr, cast_int_matrix_one_1])]

theorem image_comap_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S) = prime_degree_bounds_map_cast_int_matrix t (local_bound_matrix_image (s * t) S) := by
  dsimp only [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix]
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]

section h_arg_14382
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : left_projection_matrix ι κ' * p = left_projection_matrix ι κ) (h₂ : p * inr_matrix ι κ = inr_matrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem log_height_auxiliary_space : height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p S) = height_bound_of_log_estimate S := by
  show prime_degree_bounds_map_cast_int_matrix _ (prime_degree_bounds_map_cast_int_matrix p S) = prime_degree_bounds_map_cast_int_matrix _ S
  rw [auxiliary_space_mul, h₁]

include h₂

theorem flat_auxiliary_space : flat (prime_degree_bounds_map_cast_int_matrix p S) = prime_degree_bounds_map_cast_int_matrix q (flat S) := by
  apply inr_image_injective (ι := ι)
  rw [← left_projection_image_eq, image_comap_mul, h₁, left_projection_image_eq, auxiliary_space_mul, h₂, auxiliary_space_mul]

theorem flat_image_ratio_bound :
    Fin_101.eta_100 S - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix p S) = Fin_101.eta_100 (flat S) - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix q (flat S)) := by
  rw [flat_multiplier_bound S, flat_multiplier_bound (prime_degree_bounds_map_cast_int_matrix p S), log_height_auxiliary_space h₁, flat_auxiliary_space h₁ h₂]
  ring

theorem local_error_left_projection (ℓ : Nat.Primes) :
    A.local_matrix_error ℓ (left_projection_matrix ι κ) S + A.local_matrix_error ℓ q (flat S) ≤
      A.local_matrix_error ℓ (left_projection_matrix ι κ') (prime_degree_bounds_map_cast_int_matrix p S) + A.local_matrix_error ℓ p S := by
  classical
  have e := auxiliary_space_error_bound ℓ (left_projection_matrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [left_projection_image_eq, left_projection_image_eq, flat_auxiliary_space h₁ h₂, map_split_matrix_image ℓ transpose_inr_mul_inr,
    map_split_matrix_image ℓ transpose_inr_mul_inr, int_102.Sub.ring_map_comp_compatible, h₂, ← int_102.Sub.ring_map_comp_compatible,
    (A.pl ℓ).T.mapped_relation_eq_base transpose_inr_mul_inr]
  rfl

theorem measure_left_projection :
    A.matrix_subspace_measure (left_projection_matrix ι κ) S + A.matrix_subspace_measure q (flat S) ≤ A.matrix_subspace_measure (left_projection_matrix ι κ') (prime_degree_bounds_map_cast_int_matrix p S) + A.matrix_subspace_measure p S := by
  exact prime_log_tsum_le fun ℓ => local_error_left_projection h₁ h₂ S ℓ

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
  ext i (i' | k)
  · simp [Matrix.mul_apply, left_projection_matrix, augmented_row_matrix, option_sum_equiv, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, left_projection_matrix, augmented_row_matrix, option_sum_equiv]

theorem augmented_row_mul_inr (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v) * inr_matrix ι κ = inr_matrix ι κ' * augmented_row_matrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, inr_matrix, augmented_row_matrix, option_sum_equiv]

theorem exists_log_bound_of_flat {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.LogBoundInduction κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.LogBoundInduction ι (height_bound_of_log_estimate S) a c X y) :
    ∃ X'', X' + A.matrix_subspace_measure (left_projection_matrix ι κ) S + X ≤ X'' ∧
      A.LogBoundInduction (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := log_bound_induction_reindex (Equiv.sumEmpty ι κ).symm (t := left_projection_matrix ι κ)
      (by
        ext i (j | j)
        · simp only [left_projection_matrix, reindexing_matrix]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' wed_100 _ ih =>
    subst hT
    have h₁ := left_projection_mul_augmented_row (ι := ι) e v
    have h₂ := augmented_row_mul_inr (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (flat_auxiliary_space h₁ h₂ S).symm (by rwa [log_height_auxiliary_space h₁])
    have key := LogBoundInduction.step (option_sum_equiv ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, wed_100 k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [option_sum_equiv] <;> congr)
    have hn : option_sum_equiv ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, flat_image_ratio_bound h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.matrix_subspace_measure (left_projection_matrix ι _) S + A.matrix_subspace_measure (augmented_row_matrix e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (measure_left_projection h₁ h₂ S) le_rfl
      _ = _ + (X' + A.matrix_subspace_measure (left_projection_matrix ι _) (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (option_sum_equiv ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end ShrinkingBallSystem
end Ari_102
