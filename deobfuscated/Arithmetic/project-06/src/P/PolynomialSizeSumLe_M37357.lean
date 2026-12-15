module
public import P.PrimeIdealBound_M36452

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open MvPolynomial

namespace dedekind_local_of_polynomial_size_bounds

theorem polynomial_size_zero_1 {σ : Type} : iterated_polynomial_size (0 : MvPolynomial σ ℤ) = 0 := by
  simp [iterated_polynomial_size]

theorem polynomial_size_const_int {σ : Type} (c : ℤ) : iterated_polynomial_size (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [iterated_polynomial_size]
  · unfold iterated_polynomial_size
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem polynomial_size_sum_le_1 (hA : polynomial_size_triangle_inequality) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_size_zero_1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem polynomial_size_pow_le (hM : polynomial_size_submultiplicative) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    iterated_polynomial_size (P ^ n) ≤ iterated_polynomial_size P ^ n := by
  induction n with
  | zero => simpa using (polynomial_size_const_int (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem polynomial_size_prod_le (hM : polynomial_size_submultiplicative) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : iterated_polynomial_size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (polynomial_size_const_int (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem size_bind_monomial_le (hM : polynomial_size_submultiplicative) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, iterated_polynomial_size (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    iterated_polynomial_size (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [polynomial_size_const_int]
  refine Nat.mul_le_mul_left _ ?_
  refine (polynomial_size_prod_le hM _ _).trans ?_
  calc ∏ v ∈ m.support, iterated_polynomial_size (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (polynomial_size_pow_le hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end dedekind_local_of_polynomial_size_bounds

open dedekind_local_of_polynomial_size_bounds in
theorem polynomial_bound_of_size_submultiplicative : polynomial_size_triangle_inequality → polynomial_size_submultiplicative → prime_ideal_dedekind_local_condition := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (polynomial_size_sum_le_1 hA _ _).trans ?_
  unfold iterated_polynomial_size
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    size_bind_monomial_le hM f L hL hf m _ _ (le_totalDegree hm)

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
