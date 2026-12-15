import P.ExistsBoundedCounterexampleCondition_M07462

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem witt_vector_size_bound.mono {c c' : ℝ} {a : WittVector p S} (h : witt_vector_size_bound p K n x c a) (hc : c ≤ c') :
    witt_vector_size_bound p K n x c' a :=
  fun j hj => witt_evaluation_submodule_mono p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem witt_size_bound_zero (c : ℝ) : witt_vector_size_bound p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem witt_vector_size_bound.witt_size_teichmuller {c : ℝ} {a : WittVector p S} (h : witt_vector_size_bound p K n x c a) :
    witt_vector_size_bound p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem witt_size_sum {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, witt_vector_size_bound p K n x c (f i)) : witt_vector_size_bound p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (witt_vector_size_bound p K n x c) (fun _ _ => witt_vector_size_bound.add) (witt_size_bound_zero K n x _) h

theorem witt_vector_size_bound.pow {c : ℕ} {a : WittVector p S} (ha : witt_vector_size_bound p K n x c a) (m : ℕ) :
    witt_vector_size_bound p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_size_bound_int_cast K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem witt_vector_size_bound.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, witt_vector_size_bound p K n x c (q.coeff m)) (hθ : witt_vector_size_bound p K n x c θ)
    (hD : q.natDegree ≤ D) :
    witt_vector_size_bound p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine witt_size_sum _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end ExplicitBounds_1.PolynomialAlgebra_2
