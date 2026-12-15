import P.FinsumOverFiberEqBaseAddIte_M06603

namespace w_arith.witt_homogeneous_certificate

namespace basic_hypothesis_2

variable {μ ν F : Type} [Field F]

theorem row_indices_injective_of_minor_ne_zero {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra eva_108
  exact h (Matrix.det_zero_of_row_eq eva_108 (by ext k; simp [hij]))

theorem column_indices_injective_of_minor_ne_zero {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra eva_108
  exact h (Matrix.det_zero_of_column_eq eva_108 (by intro k; simp [hij]))

theorem minor_expansion_along_first_row {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end basic_hypothesis_2

open basic_hypothesis_2 in
theorem basic_polynomial_hypothesis_1 : basic_hypothesis_2 := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have h_ne_zero_368 : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have h_le_7653 : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) h_ne_zero_368
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra eva_108
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (row_indices_injective_of_minor_ne_zero M a' b' eva_108)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', eva_108⟩
  have hb := column_indices_injective_of_minor_ne_zero M a b hab
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants, eventually_eq_of_equal_invariants ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons eventually_eq_of_equal_invariants b with h_arg_12545
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with h_arg_5646
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with h_arg_9824
  have hu : ∀ k, u (c k) = w k := by intro k; simp [h_arg_9824, hc.eq_iff]
  refine ⟨r, u, h_le_7653, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [h_arg_12545]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [h_arg_5646, hcols] using h1.symm
  · ext i
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := minor_expansion_along_first_row M i a c
    rw [hmax] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    simp only [Matrix.mulVec, dotProduct, h_arg_9824, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ parabolic_lie_automorphism_exp_of_nilpotent_ad.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, h_arg_5646]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [h_arg_5646, h]
    · left
      push Not at hj
      simp [h_arg_9824, hj]

end w_arith.witt_homogeneous_certificate
