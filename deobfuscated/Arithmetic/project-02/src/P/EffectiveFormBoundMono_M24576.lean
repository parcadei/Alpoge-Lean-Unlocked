import P.ExistsChartForParameterFiber_M53953

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial w_arith.V.EffectiveForm_1

variable {σ τ : Type}

section Size

def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem polynomial_size_eq_sum_of_support_subset_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) : iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem polynomial_size_neg_1 (P : MvPolynomial σ ℤ) : iterated_polynomial_size (-P) = iterated_polynomial_size P := by
  simp [iterated_polynomial_size, support_neg, Int.natAbs_neg]

theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem polynomial_size_one_1 : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, polynomial_size_monomial_le]; rfl

theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [iterated_polynomial_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem nested_polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) : iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, iterated_polynomial_size (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => polynomial_size_monomial_le _ _))
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        unfold iterated_polynomial_size
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem polynomial_size_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : iterated_polynomial_size (P ^ k) ≤ iterated_polynomial_size P ^ k := by
  induction k with
  | zero => simp [polynomial_size_one_1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem polynomial_size_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ j ∈ s, f j) ≤ ∏ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_size_one_1]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_var_pow {g e : ℕ} (b : σ) (he : e ≤ g) : Bounded_1 g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := polynomial_size_monomial_le (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change iterated_polynomial_size _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem degree_coeff_bound_variable {g : ℕ} (a : σ) (hg : 1 ≤ g) : Bounded_1 g (X a : MvPolynomial σ ℤ) := by
  simpa using bounded_var_pow (g := g) a hg

theorem bounded_bind_zero_or_variable {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : Bounded_1 g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ iterated_polynomial_size (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [iterated_polynomial_size]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show iterated_polynomial_size (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [polynomial_size_monomial_le]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      iterated_polynomial_size (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (nested_polynomial_size_mul_le _ _).trans ?_
      rw [C_apply, polynomial_size_monomial_le]
      refine le_trans (Nat.mul_le_mul_left _ ((polynomial_size_prod_le _ _).trans
        (Finset.prod_le_one fun i _ =>
          (polynomial_size_pow_le _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change iterated_polynomial_size _ ≤ _
  exact ((polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem bounded_rational_shadow {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : Bounded_1 g A) (hB : Bounded_1 g B) (l : σ) :
    Bounded_1 (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change iterated_polynomial_size _ ≤ _
    rw [← hneg]
    refine (nested_polynomial_size_add_le _ _).trans ?_
    rw [polynomial_size_neg_1]
    have hX : iterated_polynomial_size (X l * B) ≤ iterated_polynomial_size B := by
      refine (nested_polynomial_size_mul_le _ _).trans ?_
      show iterated_polynomial_size (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [polynomial_size_monomial_le]
      simp
    have hA2 : iterated_polynomial_size A ≤ 2 ^ g := hA.2
    have submodule_independence : iterated_polynomial_size B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end w_arith.ExtensionMatrices.PolynomialHeight
