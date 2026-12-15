module
public import P.DerivationExtensionCriterion_M12791
import P.AbsoluteValueBoundNonneg_M68877
import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.is_surjective_mod_prime.MultiplicativeMajorantFamily

variable {G G' : ℕ → ℕ}

private theorem matrix_bound_of_pivot (pivot : prime_absolute_value_condition_8 G) (ι κ μ τ : Type) [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ) (hA : 0 < hilbert_growth_and_card_bound w A) (hC : 0 ≤ C)
    (hc : ∀ b t, w (c b t) ≤ C) (h_loc_5765 : ∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) :
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ≤
      etale_solution_of_coarsening w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ * hilbert_growth_and_card_bound w A := by
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have intermediate_field_matrix_2 : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, h_loc_5765]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x =
      (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have hlo_102 : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, intermediate_field_matrix_2]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h_loc_7667 : ∀ b a, (Θ * R) b a =
      ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun hlo_102 b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have h_loc_576 : ∀ b a, w ((Θ * R) b a) ≤ etale_solution_of_coarsening w (Fintype.card τ) * C := by
    intro b a
    rw [h_loc_7667]
    have := abs_sum_le_card_bound w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact absolute_value_det_le_factorial_mul w _ (mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _)) hC) h_loc_576
  have h2 : hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det ≤ etale_solution_of_coarsening w (Fintype.card κ).factorial :=
    determinant_growth_bound w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := hilbert_growth_bound_nonneg w A
  have hV1 := hilbert_growth_bound_nonneg w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _)) hC) _)
  have hconst : etale_solution_of_coarsening w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * C) ^ Fintype.card μ *
        etale_solution_of_coarsening w (Fintype.card κ).factorial := by
    rw [← solution_mul, ← solution_mul, ← etale_solution_pow, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl)
      ≤ w Θ.det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * (hilbert_growth_and_card_bound w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det) * hilbert_growth_and_card_bound w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

private theorem pivot_row_combination_bound (pivot : prime_absolute_value_condition_8 G) (ι κ μ τ : Type) [Fintype ι]
    [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F]
    (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F) (l r : τ → ι) (hA : 0 < hilbert_growth_and_card_bound w A)
    (hc : ∀ t, w (c t) ≤ 1)
    (h_loc_1568 : ∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧
      ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) :
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 ≤
      etale_solution_of_coarsening w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * hilbert_growth_and_card_bound w A ^ 2 := by
  classical
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set B : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hB
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with h_arg_1752
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 B := by
    ext (a | a) (b | b) <;> simp [hentry, h_loc_1568, hB, hL, hL']
  have hB' : (L * U).transpose * Matrix.diagonal c * (L' * U) =
      Matrix.fromBlocks 0 0 0 (R.transpose * B * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, h_arg_1752, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have h_loc_17543 : ∀ a b, (R.transpose * B * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hB' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have h_loc_576 : ∀ a b, w ((R.transpose * B * R) a b) ≤ etale_solution_of_coarsening w (Fintype.card τ) * 1 := by
    intro a b
    rw [h_loc_17543]
    have := abs_sum_le_card_bound w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w B.det * w R.det ^ 2 ≤
      etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := absolute_value_det_le_factorial_mul w _ (mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _)) zero_le_one) h_loc_576
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w B.det * w R.det ^ 2 = w R.det * w B.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det ≤ etale_solution_of_coarsening w (Fintype.card κ).factorial :=
    determinant_growth_bound w _ P fun α a => by
      simpa [h_arg_1752, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV1 := hilbert_growth_bound_nonneg w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : etale_solution_of_coarsening w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      etale_solution_of_coarsening w (Fintype.card μ).factorial * (etale_solution_of_coarsening w (Fintype.card τ) * 1) ^ Fintype.card μ *
        etale_solution_of_coarsening w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← solution_mul, ← solution_mul, ← etale_solution_pow, ← etale_solution_pow]; ring
  rw [hconst]
  calc w B.det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2
      ≤ w B.det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 * (hilbert_growth_and_card_bound w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w B.det * w R.det ^ 2) * (hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det) ^ 2 * hilbert_growth_and_card_bound w A ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

private theorem pivot_matrix_comparison (pivot : prime_absolute_value_condition_8 G) (ι ι' κ κ' μ : Type) [Fintype ι]
    [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F)
    (j : ι → ι') (m : κ → κ' → F) (hA : 0 < hilbert_growth_and_card_bound w A) (hA' : 0 < hilbert_growth_and_card_bound w A')
    (hl : ∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a')
    (hr : ∀ α b, A' (j α) (.inr b) = A α (.inr b)) :
    hilbert_growth_and_card_bound w A * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl) ≤
      etale_solution_of_coarsening w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
        (Fintype.card ι : ℝ) ^ Fintype.card μ) *
        (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
        (Fintype.card (κ ⊕ μ)).factorial) * (hilbert_growth_and_card_bound w A' * hilbert_growth_and_card_bound w fun α => A α ∘ .inl) := by
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := pivot ι κ μ F w A hA
  set h_loc_17497 : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with h_le_8495
  set h_loc_13693 : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols h_loc_17497 h_loc_13693 := by
    ext b (a | a) <;> simp [h_le_8495, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols h_loc_17497 h_loc_13693 * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have h_loc_6248 : h_loc_17497 * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have h_loc_8370 : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have adj_101 : h_loc_17497 = 0 :=
    calc h_loc_17497 = h_loc_17497 * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_loc_8370), Matrix.mul_one]
      _ = 0 := by rw [h_loc_6248, Matrix.zero_mul]
  have hTR : h_loc_13693 * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [adj_101] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have dif_105 : w h_loc_13693.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have h_loc_5765 : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun adj_101 b) a
      simpa [h_le_8495] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ etale_solution_of_coarsening w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) :=
    absolute_value_bound_nonneg w (Nat.cast_nonneg _)
  have hf := matrix_bound_of_pivot pivot ι' κ' μ ι F w A' c j _ hA' hC hc h_loc_5765
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = h_loc_13693 := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := determinant_growth_bound w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := hilbert_growth_bound_nonneg w A
  have hV1 := hilbert_growth_bound_nonneg w (fun α => A α ∘ .inl)
  have hV1' := hilbert_growth_bound_nonneg w (fun α => A' α ∘ .inl)
  have root_relations : 0 ≤ etale_solution_of_coarsening w (Fintype.card (κ ⊕ μ)).factorial := absolute_value_bound_nonneg w (Nat.cast_nonneg _)
  have h_loc_18732 : hilbert_growth_and_card_bound w A * w R.det ≤
      etale_solution_of_coarsening w (Fintype.card (κ ⊕ μ)).factorial * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) :=
    calc hilbert_growth_and_card_bound w A * w R.det ≤ hilbert_growth_and_card_bound w A * w R.det * (hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = hilbert_growth_and_card_bound w A * (w P.det * w R.det) * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  have hconst : ∀ a b d : ℝ, etale_solution_of_coarsening w (a * b ^ Fintype.card μ * d) =
      etale_solution_of_coarsening w a * etale_solution_of_coarsening w b ^ Fintype.card μ * etale_solution_of_coarsening w d := fun a b d => by
    rw [etale_solution_pow, solution_mul, solution_mul]
  calc hilbert_growth_and_card_bound w A * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl)
      = hilbert_growth_and_card_bound w A * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl) * (w h_loc_13693.det * w R.det) := by rw [dif_105, mul_one]
    _ = (hilbert_growth_and_card_bound w A * w R.det) * (w h_loc_13693.det * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (etale_solution_of_coarsening w (Fintype.card (κ ⊕ μ)).factorial * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl)) *
          (etale_solution_of_coarsening w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
            (Fintype.card ι : ℝ) ^ Fintype.card μ)) *
            etale_solution_of_coarsening w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
            hilbert_growth_and_card_bound w A') :=
        mul_le_mul h_loc_18732 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg root_relations hV1)
    _ = _ := by rw [hconst]; ring

private theorem factorial_mul_pow_le_lift (hG : Lift G G') (i k m t : ℕ) :
    k.factorial * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.mat_101 (h.factorial_mul_exp_pow_le hm) (h.pow_le_span_bounded_monomials ht hm)
  have h2 : k.factorial ≤ G^[2] (i + k + m + t) := h.up (h.factorial_mul_exp_pow_le hk) (by norm_num)
  exact hG.le (h.mat_101 h2 h1) (by norm_num)

private theorem factorial_sq_mul_pow_le_lift (hG : Lift G G') (i k m t : ℕ) :
    k.factorial ^ 2 * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.mat_101 (h.factorial_mul_exp_pow_le hm) (h.pow_le_span_bounded_monomials ht hm)
  have h2 : k.factorial * k.factorial ≤ G^[2] (i + k + m + t) :=
    h.mat_101 (h.factorial_mul_exp_pow_le hk) (h.factorial_mul_exp_pow_le hk)
  rw [sq]
  exact hG.le (h.mat_101 h2 h1) (by norm_num)

private theorem factorial_mul_growth_pow_le_lift (hG : Lift G G') (i i' k k' m : ℕ) :
    k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m * (k + m).factorial ≤
      G' (i + i' + k + k' + m) := by
  have h := hG.1
  have hk' : k' ≤ G^[0] (i + i' + k + k' + m) := by show k' ≤ i + i' + k + k' + m; omega
  have hm : m ≤ G^[0] (i + i' + k + k' + m) := by show m ≤ i + i' + k + k' + m; omega
  have hi : i ≤ G^[0] (i + i' + k + k' + m) := by show i ≤ i + i' + k + k' + m; omega
  have global_bound_of_local_estimates_1 : k + m ≤ G^[0] (i + i' + k + k' + m) := by show k + m ≤ i + i' + k + k' + m; omega
  have h_le_2065 : i + k + m ≤ G^[0] (i + i' + k + k' + m) := by
    show i + k + m ≤ i + i' + k + k' + m; omega
  have a1 : m.factorial * i ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.mat_101 (h.factorial_mul_exp_pow_le hm) (h.pow_le_span_bounded_monomials hi hm)
  have a2 : k'.factorial * (m.factorial * i ^ m) ≤ G^[3] (i + i' + k + k' + m) :=
    h.mat_101 (h.up (h.factorial_mul_exp_pow_le hk') (by norm_num)) a1
  have a3 : G (i + k + m) ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.pow_le_span_bounded_monomials (h.apply_le_iterate_succ h_le_2065) (h.up hm (by norm_num))
  have le_one_sub_inv_mul : k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m ≤ G^[4] (i + i' + k + k' + m) :=
    h.mat_101 a2 (h.up a3 (by norm_num))
  exact hG.le (h.mat_101 le_one_sub_inv_mul (h.up (h.factorial_mul_exp_pow_le global_bound_of_local_estimates_1) (by norm_num))) (by norm_num)

theorem prime_absolute_value_estimate : determinant_bounds_of_block_normalization := by
  intro G G' hG pivot
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l hA hc h_loc_5765
    have hb := matrix_bound_of_pivot pivot ι κ μ τ F w A c l 1 hA zero_le_one hc h_loc_5765
    rw [one_pow, mul_one] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (coarsening_bound_mono w ?_) (hilbert_growth_bound_nonneg w A))
    exact_mod_cast factorial_mul_pow_le_lift hG _ _ _ _
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l r hA hc h_loc_1568
    refine (pivot_row_combination_bound pivot ι κ μ τ F w A c l r hA hc h_loc_1568).trans
      (mul_le_mul_of_nonneg_right (coarsening_bound_mono w ?_) (sq_nonneg _))
    exact_mod_cast factorial_sq_mul_pow_le_lift hG _ _ _ _
  · intro ι ι' κ κ' μ _ _ _ _ _ _ _ _ F _ w A A' j m hA hA' hl hr
    refine (pivot_matrix_comparison pivot ι ι' κ κ' μ F w A A' j m hA hA' hl hr).trans
      (mul_le_mul_of_nonneg_right (coarsening_bound_mono w ?_)
        (mul_nonneg (hilbert_growth_bound_nonneg w _) (hilbert_growth_bound_nonneg w _)))
    rw [Fintype.card_sum]
    exact_mod_cast factorial_mul_growth_pow_le_lift hG _ _ _ _ _

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
