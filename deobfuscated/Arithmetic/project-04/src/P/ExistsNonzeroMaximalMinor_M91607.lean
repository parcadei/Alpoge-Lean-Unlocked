module
public import P.ExistsAlgClosedValuationExtension_M83298
public import P.EtaleSolutionOfCoarsening_M30813

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.AbsoluteDeterminant
open Matrix Module

theorem abs_det_submatrix_le_1 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ hilbert_growth_and_card_bound w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem exists_nonzero_minor {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < hilbert_growth_and_card_bound w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : hilbert_growth_and_card_bound w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [hilbert_growth_and_card_bound, hf, Real.iSup_const_zero]
  linarith

theorem exists_nonzero_maximal_minor {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hlo_136, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hlo_136.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_linIndep_29 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_29)).ne_zero

theorem mul_inv_entry_eq_det_ratio {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem maximal_minor_bound {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (eva_108 : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have height_linear_forms_le : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mul_inv_entry_eq_det_ratio, map_div₀, height_linear_forms_le, div_le_one (w.pos eva_108)]
  exact hmax _

theorem submatrix_rows_mul {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem submatrix_from_cols {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def selection_matrix_1 (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem selection_matrix_mul {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : selection_matrix_1 F f * Y = Y.submatrix f id := by
  ext i j
  simp [selection_matrix_1, Matrix.mul_apply, ite_mul]

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.AbsoluteDeterminant

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Matrix Module w_arith.V.weighted_order_bound.is_surjective_mod_prime.AbsoluteDeterminant

theorem absolute_value_matrix_estimate : determinant_product_lower_bounds := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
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

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
