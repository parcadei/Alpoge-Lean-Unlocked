module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open MvPolynomial Finset

private lemma tuple_height_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : tuple_height P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold tuple_height
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma tuple_height_zero {σ : Type} : tuple_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [tuple_height]

private lemma tuple_height_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    tuple_height (P + Q) ≤ tuple_height P + tuple_height Q := by
  classical
  rw [tuple_height_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    tuple_height_eq_sum_of_support_subset P _ subset_union_left,
    tuple_height_eq_sum_of_support_subset Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma tuple_height_sum_le {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    tuple_height (∑ i ∈ s, P i) ≤ ∑ i ∈ s, tuple_height (P i) :=
  Finset.le_sum_of_subadditive tuple_height tuple_height_zero.le tuple_height_add_le s P

private lemma tuple_height_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    tuple_height (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [tuple_height]
  · simp [tuple_height, support_monomial, hc, coeff_monomial]

private lemma tuple_height_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    tuple_height (P * Q) ≤ tuple_height P * tuple_height Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (tuple_height_sum_le _ _).trans ?_
  calc ∑ a ∈ P.support, tuple_height (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (tuple_height_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [tuple_height_monomial, Int.natAbs_mul]
    _ = tuple_height P * tuple_height Q := by
        rw [tuple_height, tuple_height, Finset.sum_mul_sum]

private lemma tuple_height_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    tuple_height (rename f P) ≤ tuple_height P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (tuple_height_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tuple_height_monomial]

theorem local_log_estimates : LocalLogBounds := by
  intro σ τ f
  refine ⟨fun ι s P => tuple_height_sum_le s P, tuple_height_mul_le, tuple_height_rename_le f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', tuple_height_monomial]
  · rw [X, tuple_height_monomial, Int.natAbs_one]

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
