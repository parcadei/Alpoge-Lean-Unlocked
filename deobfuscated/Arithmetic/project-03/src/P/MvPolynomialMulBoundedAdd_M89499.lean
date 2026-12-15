module
public import P.PrimeIdealBound_M36452

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open MvPolynomial

namespace prime_measure_reduction

theorem polynomial_size_one_1 {σ : Type} : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  unfold iterated_polynomial_size
  rw [support_one]
  simp

theorem bounded_of_variable_or_constant {σ : Type} : w_arith.V.EffectiveForm_1.Bounded_1 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (polynomial_size_one_1 (σ := σ)).le
  simp only [iterated_polynomial_size] at h
  exact h

theorem mv_polynomial_mul_bounded_add (hM : polynomial_size_submultiplicative) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : w_arith.V.EffectiveForm_1.Bounded_1 g P) (hQ : w_arith.V.EffectiveForm_1.Bounded_1 h Q) :
    w_arith.V.EffectiveForm_1.Bounded_1 (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := hM P Q
  have hP2 : iterated_polynomial_size P ≤ 2 ^ g := hP.2
  have h_le_3344 : iterated_polynomial_size Q ≤ 2 ^ h := hQ.2
  show iterated_polynomial_size (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 h_le_3344)

end prime_measure_reduction

open prime_measure_reduction in
theorem dedekind_arithmetic_of_submultiplicative : polynomial_size_submultiplicative → bounded_finset_prod_of_bounded := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bounded_of_variable_or_constant (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mv_polynomial_mul_bounded_add hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
