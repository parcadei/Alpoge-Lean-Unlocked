module
public import P.IntegralHeightCondition_M15122

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

def auxiliary_polynomial_triple (n : ℕ) : Fin 3 → MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ :=
  ![∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)),
    MvPolynomial.X (.inr (.inr 1)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inr 0)) - 1]

def coefficient_vector (n : ℕ) (φ : ℤ[X]) (m : ℤ) : Fin (n + 1) ⊕ Fin 2 → ℚ :=
  Sum.elim (fun i => (φ.coeff i : ℚ)) ![(m : ℚ), (n : ℚ)]

def rational_coordinate_tuple (x y : ℤ) : Unit ⊕ Fin 3 → ℚ :=
  Sum.elim (fun _ => (x : ℚ)) ![(y : ℚ), (x : ℚ) + 1, (y : ℚ) + 1]

def rational_polynomial_row (n : ℕ) (φ : ℤ[X]) (x y : ℤ) : Unit → Unit ⊕ Fin 3 → ℚ := fun _ =>
  Sum.elim (fun _ => 1) ![-((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ), 1,
    -((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ)]


private theorem sum_abs_coeff_eq_of_support_subset {σ : Type} (p : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : ∑ a ∈ p.support, (p.coeff a).natAbs = ∑ a ∈ s, (p.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    rw [ha, Int.natAbs_zero]

private theorem sum_nat_abs_coeff_add_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  rw [sum_abs_coeff_eq_of_support_subset (p + q) MvPolynomial.support_add,
    sum_abs_coeff_eq_of_support_subset p Finset.subset_union_left,
    sum_abs_coeff_eq_of_support_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    exact Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem coeff_norm_sub_le_1 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p - q).support, ((p - q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  rw [sub_eq_add_neg]
  refine (sum_nat_abs_coeff_add_le p (-q)).trans_eq ?_
  simp only [MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem coeff_mass_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (sum_nat_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_nat_abs_coeff_monomial_le_1 {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (MvPolynomial.monomial d c).support, ((MvPolynomial.monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [sum_abs_coeff_eq_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

private theorem coeff_norm_monomial_bound {σ : Type} (a b c : σ) (i j : ℕ) :
    ∑ d ∈ (MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).support,
      ((MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  exact (sum_nat_abs_coeff_monomial_le_1 _ _).trans_eq (by norm_num)

private theorem sum_nat_abs_coeff_X_le_one {σ : Type} (a : σ) :
    ∑ d ∈ (MvPolynomial.X a : MvPolynomial σ ℤ).support, ((MvPolynomial.X a : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
  exact sum_nat_abs_coeff_monomial_le_1 _ _

private theorem sum_abs_coeff_one_le {σ : Type} :
    ∑ d ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  exact sum_nat_abs_coeff_monomial_le_1 _ _

private theorem bounded_variable_sub_sub_one {σ : Type} (g : ℕ) (hg : 2 ≤ g) (a b : σ) :
    Bounded_1 g (MvPolynomial.X a - MvPolynomial.X b - 1 : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans ?_) ?_)
    · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
    · rw [MvPolynomial.totalDegree_one]
      omega
  · have h4 : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    refine (coeff_norm_sub_le_1 _ _).trans ?_
    have := (coeff_norm_sub_le_1 (MvPolynomial.X a : MvPolynomial σ ℤ) (MvPolynomial.X b))
    have := sum_nat_abs_coeff_X_le_one (σ := σ) a
    have := sum_nat_abs_coeff_X_le_one (σ := σ) b
    have := sum_abs_coeff_one_le (σ := σ)
    omega

private theorem sum_abs_coeff_binary_form_le (n : ℕ) :
    Bounded_1 (2 * n + 3) (∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)) :
      MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
      omega
    · rw [MvPolynomial.totalDegree_X]
      omega
  · refine (coeff_norm_sub_le_1 _ _).trans ?_
    have h1 := (coeff_mass_sum_le Finset.univ _).trans
      (Finset.sum_le_sum fun (i : Fin (n + 1)) _ => coeff_norm_monomial_bound (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3)
        (.inl (.inl i)) (.inr (.inl ())) (.inr (.inr 0)) i (n - i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := sum_nat_abs_coeff_X_le_one (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) (.inl (.inr 0))
    have h3 : 2 * n + 3 < 2 ^ (2 * n + 3) := Nat.lt_two_pow_self
    omega


private theorem coeff_smul_sub_mul_derivative (n : ℕ) (φ : ℤ[X]) (j : ℕ) :
    (n • φ - X * derivative φ).coeff j = ((n : ℤ) - j) * φ.coeff j := by
  rcases j with _ | j
  · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
    simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

private theorem cast_padic_coordinate_eval (k : ℕ) (ψ : ℤ[X]) (x y : ℤ) :
    ((padic_coordinate_eval k ψ x y : ℤ) : ℚ) =
      ∑ i : Fin (k + 1), (ψ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k - i) := by
  rw [padic_coordinate_eval, Fin.sum_univ_eq_sum_range (fun i => (ψ.coeff i : ℚ) * (x : ℚ) ^ i * (y : ℚ) ^ (k - i))]
  push_cast
  rfl

private theorem coordinate_eval_y_derivative (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (((k + 1 - i : ℕ) : ℚ) * (y : ℚ) ^ (k + 1 - i - 1)) =
      ((padic_coordinate_eval k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_castSucc, cast_padic_coordinate_eval]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_smul_sub_mul_derivative]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.cast_sub (by omega), show k + 1 - (i : ℕ) - 1 = k - i by omega]
  push_cast
  ring

private theorem coordinate_eval_x_derivative (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (y : ℚ) ^ (k + 1 - i) * ((φ.coeff i : ℚ) * (((i : ℕ) : ℚ) * (x : ℚ) ^ ((i : ℕ) - 1))) =
      ((padic_coordinate_eval k (derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_succ, cast_padic_coordinate_eval]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_mul, mul_zero, zero_add, coeff_derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
  push_cast
  ring

theorem bounded_coordinate_polynomial_2 (n : ℕ) (i : Fin 3) : Bounded_1 (2 * n + 3) (auxiliary_polynomial_triple n i) := by
  fin_cases i
  · exact sum_abs_coeff_binary_form_le n
  · exact bounded_variable_sub_sub_one _ (by omega) _ _
  · exact bounded_variable_sub_sub_one _ (by omega) _ _

theorem homogeneous_evaluation_relation {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y : ℤ} (heq : padic_coordinate_eval n φ x y = m)
    (h_loc_10489 : padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y ≠ 0) :
    polynomial_direction_condition_2 (auxiliary_polynomial_triple n) (coefficient_vector n φ m) (rational_coordinate_tuple x y) (rational_polynomial_row n φ x y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h_loc_10489
  have h_loc_8645 : ((padic_coordinate_eval k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h_loc_10489
  have h_loc_20843 : ((padic_coordinate_eval k (((k : ℤ[X]) + 1) * φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by
    simpa [nsmul_eq_mul] using h_loc_8645
  have h0 : ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k + 1 - i) = m := by
    rw [← cast_padic_coordinate_eval, heq]
  have hY := coordinate_eval_y_derivative k φ x y
  have hX := coordinate_eval_x_derivative k φ x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [auxiliary_polynomial_triple, coefficient_vector, rational_coordinate_tuple, h0]
  · rw [Matrix.det_fin_three]
    simpa [auxiliary_polynomial_triple, coefficient_vector, rational_coordinate_tuple, Derivation.leibniz, Derivation.leibniz_pow, hY] using h_loc_20843
  · intro s t
    simp [rational_polynomial_row]
  · intro s i
    fin_cases i <;> simp [Fintype.sum_sum_type, Fin.sum_univ_three, rational_polynomial_row, auxiliary_polynomial_triple, coefficient_vector, rational_coordinate_tuple,
      Derivation.leibniz, Derivation.leibniz_pow, hY, hX, neg_div, h_loc_20843]

end Corollaries_1.Integral
