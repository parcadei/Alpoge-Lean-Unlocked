module
public import P.DerivationExtensionCriterion_M12791
public import P.ExistsNonzeroMaximalMinor_M91607

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open Matrix Module w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.is_surjective_mod_prime.AbsoluteDeterminant

private theorem exists_block_matrix_of_positive_volume (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < hilbert_growth_and_card_bound w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ etale_solution_of_coarsening w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ hilbert_growth_and_card_bound w A * (w P.det * w R.det) := by
  classical
  let h_loc_23434 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let h_loc_20084 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols h_loc_23434 h_loc_20084 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := exists_nonzero_minor w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, h_loc_23434 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ := exists_nonzero_maximal_minor h_loc_23434 hκ
  have : Nonempty (κ → ι) := ⟨pair_eq_code_of_equality⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (h_loc_23434.submatrix f id).det
  have hM1 : (h_loc_23434.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos eq_zero_of_rat_mul_integral).trans_le (hf1 pair_eq_code_of_equality))
  set P := (h_loc_23434.submatrix f1 id)⁻¹ with h_loc_20177
  have hP : ∀ α a, w ((h_loc_23434 * P) α a) ≤ 1 := maximal_minor_bound w h_loc_23434 f1 hf1 hM1
  have hI1 : (h_loc_23434 * P).submatrix f1 id = 1 := by
    rw [submatrix_rows_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := h_loc_20084.submatrix f1 id with h_loc_13171
  set B := h_loc_20084 - h_loc_23434 * P * C with h_arg_4920
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (h_loc_23434 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨h_le_1653, hf2'⟩ := exists_nonzero_maximal_minor B hB
  have : Nonempty (μ → ι) := ⟨h_le_1653⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 h_le_1653))
  set R := (B.submatrix f2 id)⁻¹ with h_loc_18331
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := maximal_minor_bound w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [submatrix_rows_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have map_zeta_ratio : (B * R).submatrix f1 id = 0 := by rw [submatrix_rows_mul, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (h_loc_23434 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, h_arg_4920, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (h_loc_23434 * P) C R, Matrix.mul_assoc h_loc_23434 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := selection_matrix_1 F f2 - (h_loc_23434 * P).submatrix f2 id * selection_matrix_1 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have aeval_factorization : ∀ (ν : Type) (f : ν → ι) i, w (selection_matrix_1 F f i α) ≤ 1 := fun ν f i => by
      simp only [selection_matrix_1, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((h_loc_23434 * P) (f2 b) a * selection_matrix_1 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (aeval_factorization _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = selection_matrix_1 F f2 b α - ∑ a, (h_loc_23434 * P) (f2 b) a * selection_matrix_1 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold etale_solution_of_coarsening
    split_ifs with hna
    · refine (hna _ _).trans (max_le (aeval_factorization _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (h_loc_23434 * P) (f2 b) a * selection_matrix_1 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [aeval_factorization _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, selection_matrix_mul, selection_matrix_mul, submatrix_from_cols,
      submatrix_from_cols, hI1, map_zeta_ratio, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have wed_100 := abs_det_submatrix_le_1 w h_loc_23434 f1
    have hpos := w.pos hM1
    rw [h_loc_20177, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact wed_100
  · have h_loc_3813 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((h_loc_23434 * P).submatrix f2 id) 1 := by
      rw [← submatrix_rows_mul, hU, ← hI1, ← map_zeta_ratio, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have dif_105 := congrArg (fun M => w M.det) h_loc_3813
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at dif_105
    have wed_100 : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ hilbert_growth_and_card_bound w A :=
      abs_det_submatrix_le_1 w (Matrix.of A) _
    rw [← dif_105]
    exact mul_le_mul_of_nonneg_right wed_100 (mul_nonneg (w.nonneg _) (w.nonneg _))

private theorem coarsening_bound_mono {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    etale_solution_of_coarsening w N ≤ etale_solution_of_coarsening w N' := by
  unfold etale_solution_of_coarsening
  split_ifs
  · exact le_rfl
  · exact h

private theorem succ_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have exists_strip_exp_power : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have h_loc_21002 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := exists_strip_exp_power 98
  have := hL.2 b
  omega

theorem prime_matrix_estimate_of_absolute_values : block_normalization_of_lift := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := exists_block_matrix_of_positive_volume ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (coarsening_bound_mono w ?_), h3, h4, h5⟩
  have := succ_le_lift hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
