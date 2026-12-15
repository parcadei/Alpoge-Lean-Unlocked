import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.MatrixAbsoluteValue_1

open Matrix

variable {k J : Type} {r : ℕ}

theorem bound_of_disjoint_prime_supports [Field k] {ι : Type} {v : AbsoluteValue k ℝ} (wed_100 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem valuation_constant_eq_sup_minors [Field k] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) :
    valuation_constant v A 1 = ⨆ σ : Fin r → J, v (A.submatrix id σ).det := by
  simp [valuation_constant]

theorem abs_det_submatrix_le_valuation_constant [Field k] [Finite J] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k)
    (σ : Fin r → J) :
    v (A.submatrix id σ).det ≤ valuation_constant v A 1 := by
  rw [valuation_constant_eq_sup_minors]
  exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    (Set.finite_range _).bddAbove σ

theorem update_col_submatrix [Field k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem mul_vec_row_linear_combination [Field k] [Fintype J] (A : Matrix (Fin r) J k) (c : J → k) :
    A *ᵥ c = ∑ j, c j • fun l => A l j := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_update_col_mul_vec_eq_sum [Field k] [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (i : Fin r) (c : J → k) :
    ((A.submatrix id σ).updateCol i (A *ᵥ c)).det =
      ∑ j, c j * (A.submatrix id (Function.update σ i j)).det := by
  rw [← Matrix.cramer_apply, mul_vec_row_linear_combination, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
    update_col_submatrix]

theorem mul_vec_sum_fibers_eq_submatrix_mul_vec [Field k] [Fintype J] [DecidableEq J] (A : Matrix (Fin r) J k)
    (σ : Fin r → J) (x : Fin r → k) :
    A *ᵥ (fun j => ∑ m, if σ m = j then x m else 0) = A.submatrix id σ *ᵥ x := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end w_arith.ValuedFieldExtensions_5.RingExpr.MatrixAbsoluteValue_1

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Matrix MatrixAbsoluteValue_1

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro _ k J _ _ r v A ω wed_100 _ hpos y
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩ σ i
    rw [det_update_col_mul_vec_eq_sum]
    refine bound_of_disjoint_prime_supports wed_100 _ _ hpos.le fun j _ => ?_
    rw [map_mul]
    calc v (c j) * v (A.submatrix id (Function.update σ i j)).det
        ≤ 1 * valuation_constant v A 1 := mul_le_mul (hc j) (abs_det_submatrix_le_valuation_constant v A _) (v.nonneg _) zero_le_one
      _ = valuation_constant v A 1 := one_mul _
  · intro H
    have eva_108 : Nonempty (Fin r → J) := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [valuation_constant_eq_sup_minors, Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    rw [← valuation_constant_eq_sup_minors] at hσ
    set B := A.submatrix id σ with hB
    have dif_105 : B.det ≠ 0 := v.pos_iff.mp (hσ ▸ hpos)
    set x : Fin r → k := (B.det)⁻¹ • B.cramer y with hx
    have h_le_8727 : ∀ m, v (x m) ≤ 1 := fun m => by
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.cramer_apply, hσ,
        inv_mul_le_iff₀ hpos, mul_one]
      exact H σ m
    refine ⟨fun j => ∑ m, if σ m = j then x m else 0, fun j => ?_, ?_⟩
    · refine bound_of_disjoint_prime_supports wed_100 _ _ zero_le_one fun m _ => ?_
      split_ifs
      · exact h_le_8727 m
      · simp
    · rw [mul_vec_sum_fibers_eq_submatrix_mul_vec, ← hB, hx, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ dif_105, one_smul]

end w_arith.ValuedFieldExtensions_5.RingExpr
