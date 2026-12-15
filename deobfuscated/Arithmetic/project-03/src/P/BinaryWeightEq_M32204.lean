module
public import P.DyadicScaleBounds_M53251

@[expose] public section

namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

private theorem binary_weight_eq (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (w_arith.Roth_1.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, w_arith.Roth_1.wt]

private theorem exists_support_zero_of_var_not_dvd {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
    (h : ¬ (X i : MvPolynomial (Fin 2) R) ∣ f) : ∃ m ∈ f.support, m i = 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (hc m hm)
  rw [show (X i : MvPolynomial (Fin 2) R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul,
    add_tsub_cancel_of_le hle]

theorem weight_product_dvd_degree : binary_polynomial_condition_1 := by
  intro a b δ Φ hD
  rcases hD.linear_dependence_of_minpoly_degree_bound with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := exists_support_zero_of_var_not_dvd 0 h0
    obtain ⟨n, hn, hn1⟩ := exists_support_zero_of_var_not_dvd 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [binary_weight_eq, hm0] at e1
    rw [binary_weight_eq, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.eventually_distance_bound_of_rationality.mul_dvd_of_dvd_of_dvd ha hb

end w_arith.Roth_1.NaturalScalarFamilyCondition
