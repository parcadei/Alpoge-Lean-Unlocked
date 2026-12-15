import P.CardSymSquareLe_M78776
import P.NumberFieldCountingEstimate_M73395
import P.Core_M72772

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis Height Module

variable {g M : ℕ}

theorem logarithmic_linear_growth_bound {e : ℕ} (he : e ≠ 0) (hL : signed_level_realization g e ≤ M) (h₄ : 4 ∣ M) :
    uniform_real_growth_condition g M (matrix_size_bound_3 g - 1 / e) fun d => level_bound_2 g M e * d := by
  have hpos : 0 < rank_bound_1 g := by
    unfold rank_bound_1 matrix_dimension_bound_1
    positivity
  have hlt : 512 * 4 ^ g * e * permuted_coordinate_matrix g * g ^ 2 * (g + 1).factorial < M := by
    unfold signed_level_realization at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, fil_101, s, n, hX⟩ := character_scale_and_height (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω h_mem_2487 L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h_mem_2487
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω h_mem_2487
  have hD : 0 < matrix_size_bound_3 g := by
    unfold matrix_size_bound_3
    omega
  have hle : 4 ^ g ≤ 4 * matrix_size_bound_3 g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (FiniteRelationWitnesses (Fin g) 2) + (4 * matrix_size_bound_3 g * (4 ^ g * e) - 4 ^ g) =
      4 * matrix_size_bound_3 g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have comparison_value : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * permuted_coordinate_matrix g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * permuted_coordinate_matrix g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.num_100 hA (decay χ hχ) fil_101 comparison_value card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, theta_value_factorization h_mem_2487.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := ind_102.HeightAxioms.normalized_log_height_map_1 (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [relative_height, div_add' _ _ _ m.ne', le_div_iff₀ m, level_bound_2]
  generalize cone_polynomial_complexity_bound (exponent_bound_1 (archimedean_matrix_height g M) (4 * matrix_size_bound_3 g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((matrix_size_bound_3 g - 1 / e) * logHeight y * finrank L L') =
      (4 * matrix_size_bound_3 g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem computable_permuted_coordinate_matrix : Computable permuted_coordinate_matrix := by
  unfold permuted_coordinate_matrix
  fun_prop

theorem computable_signed_level_realization : Computable₂ signed_level_realization := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, permuted_coordinate_matrix (g p) = R p) →
      Computable fun p => signed_level_realization (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [signed_level_realization, rank_bound_1, matrix_dimension_bound_1, hR]
    repeat' with_reducible first
      | assumption | exact ind_102.val_166.const _ | apply ind_102.val_166.add | apply ind_102.val_166.mul | apply ind_102.val_166.pow | apply ind_102.val_166.counting_profile_condition_factorial
  exact h _ _ _ .fst .snd (computable_permuted_coordinate_matrix.comp .fst) fun _ => rfl

theorem computable_growth_constant : Computable fun x : ℕ × ℕ × ℕ => level_bound_2 x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, permuted_coordinate_matrix (g p) = R p) →
      Computable fun p => archimedean_matrix_height (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [archimedean_matrix_height, hR]
    repeat' with_reducible first
      | assumption | exact ind_102.val_166.const _ | apply ind_102.val_166.add | apply ind_102.val_166.mul | apply ind_102.val_166.pow | apply ind_102.val_166.counting_profile_condition_factorial
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => exponent_bound_1 (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold exponent_bound_1
    repeat' with_reducible first
      | assumption | exact ind_102.val_166.const _ | apply ind_102.val_166.add | apply ind_102.val_166.mul | apply ind_102.val_166.pow
  have h₃ : Computable matrix_size_bound_3 := by
    unfold matrix_size_bound_3
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (computable_permuted_coordinate_matrix.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (computable_polynomial_complexity.comp h₄).of_eq fun _ => rfl

end NumberFieldEmbeddings_1
