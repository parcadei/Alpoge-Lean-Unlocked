module
public import P.ExistsSectionDerivativeMatrix_M93135
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Polynomial w_arith.V.EffectiveForm_1

variable {τ : Type}

private theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 τ τ g g' P 0).1 h hP

private theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial τ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 τ τ g g 0 0).2.1

private theorem bounded_add_2 {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_coeff_variable_mul {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, Bounded_1 B (p.coeff k)) (k : ℕ) : Bounded_1 B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using bounded_zero_1 B
  | succ k => simpa [coeff_X_mul] using h k

private theorem bounded_coeff_constant {B : ℕ} {t : MvPolynomial τ ℤ} (h : Bounded_1 B t) (k : ℕ) :
    Bounded_1 B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, bounded_zero_1 B]

private theorem exists_pseudo_division_of_monomial {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, Bounded_1 g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, Bounded_1 (j * (g + 1)) (q.coeff k) ∧ Bounded_1 (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using bounded_zero_1 0, ?_⟩⟩
    simpa using bounded_coeff_constant ((bombieri_lang_height_conjecture_holds_1 τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : Bounded_1 g a := hν n
    refine ⟨C a * (X * q) + C t, C a * (X * r) - C t * ν, ?_, ?_, ?_, fun k => ?_⟩
    · linear_combination C a * X * hqr
    · have top : ∀ k, n ≤ k → (C a * (X * r) - C t * ν).coeff k = 0 := by
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
        rcases hk.eq_or_lt with h | h
        · rw [show k = n - 1 by omega, Nat.sub_add_cancel hn]
          change a * t - t * a = 0
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
            coeff_eq_zero_of_natDegree_lt h]
          ring
      have := natDegree_le_iff_coeff_eq_zero.2 fun k (hk : n - 1 < k) => top k (by omega)
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_le (R := MvPolynomial τ ℤ)
      omega
    · have hj : g + j * (g + 1) + 1 = (j + 1) * (g + 1) := by ring
      rw [← hj, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, sub_eq_add_neg]
      refine ⟨bounded_add_2 (mv_polynomial_mul_bounded_add ha (bounded_coeff_variable_mul                     (fun k => (hB k).1) k))
        (effective_form_bound_mono (by omega) (bounded_coeff_constant (hB (n - 1)).2            k)),
        bounded_add_2 (mv_polynomial_mul_bounded_add ha (bounded_coeff_variable_mul (fun k                    => (hB k).2) k)) ?_⟩
      exact (bombieri_lang_height_conjecture_holds_1 τ τ _ 0 _ 0).2.2.2.2.1
        (effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (hB (n - 1)).2 (hν        k)))

theorem multivariate_polynomial_result : multivariate_polynomial_condition_95 := by
  intro τ g e j ν hν hn h_le_7686
  have ha : Bounded_1 g ν.leadingCoeff := hν.2 _
  have ten_101 := (bombieri_lang_height_conjecture_holds_1 τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using bounded_zero_1 _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [effective_form_bound_mono (by nlinarith) (ten_101 e), bounded_zero_1 _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := exists_pseudo_division_of_monomial ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_le_7686
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ h_le_7686, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨effective_form_bound_mono hs (mv_polynomial_mul_bounded_add (ten_101 _) (hB k).1),
      effective_form_bound_mono hs (mv_polynomial_mul_bounded_add (ten_101 _) (hB k).2)⟩

end w_arith.scalar_extension_condition_1.EffectiveForm_1
