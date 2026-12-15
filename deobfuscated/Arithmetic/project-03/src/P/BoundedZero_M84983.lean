module
public import P.PolynomialDimensionBound_M19990

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100

section CommonModulusApproximation_1
open MvPolynomial

private def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvp_100 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold mvp_100
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvp_100 (P + Q) ≤ mvp_100 P + mvp_100 Q := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 (P + Q) (S := P.support ∪ Q.support) support_add,
    absolute_size_eq_sum_of_support_subset_1 P Finset.subset_union_left, absolute_size_eq_sum_of_support_subset_1 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) : mvp_100 (-P) = mvp_100 P := by
  simp [mvp_100, support_neg]

private theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : mvp_100 (monomial s c) = c.natAbs := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 _ (S := {s}) support_monomial_subset]
  simp

private theorem polynomial_size_product_bound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvp_100 (P * Q) ≤ mvp_100 P * mvp_100 Q := by
  have hz : mvp_100 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvp_100]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive mvp_100 hz.le coe_107 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive mvp_100 hz.le coe_107 _ _).trans ?_
  simp only [monomial_mul_monomial, sum_nat_abs_coeff_monomial_2, Int.natAbs_mul]
  rw [mvp_100, mvp_100, Finset.sum_mul_sum]

private theorem bounded_zero_1 {σ : Type} (b : ℕ) : Bounded_1 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

private theorem bounded_sub_mul {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : Bounded_1 b P)
    (hc : Bounded_1 b c) (hw : Bounded_1 g w) : Bounded_1 (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : mvp_100 (P - c * w) ≤ mvp_100 P + mvp_100 c * mvp_100 w := by
      rw [sub_eq_add_neg]
      exact (coe_107 _ _).trans (by rw [sum_nat_abs_coeff_neg]; exact Nat.add_le_add_left (polynomial_size_product_bound_3 _ _) _)
    have h2 : mvp_100 c * mvp_100 w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : mvp_100 P ≤ 2 ^ b := hP.2
    show mvp_100 (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end CommonModulusApproximation_1

open Polynomial

private theorem pow_succ_mod_by_monic {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have h_ne_zero_699 : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree h_ne_zero_699]; exact degree_modByMonic_lt _ hW
  have exists_weighted_homogeneous_monic_relation : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree h_ne_zero_699, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr exists_weighted_homogeneous_monic_relation]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem monic_remainder_bound : monic_power_remainder_coeff_bound := by
  intro σ g k W hW h_le_6269
  by_cases polynomial_condition_6 : W = 1
  · subst polynomial_condition_6
    intro j
    simpa [modByMonic_one] using bounded_zero_1 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact polynomial_condition_6 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [Bounded_1]
    · exact bounded_zero_1 _
  | succ k ih =>
    intro j
    rw [pow_succ_mod_by_monic hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine bounded_sub_mul ?_ (ih _) (h_le_6269 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact bounded_zero_1 _
    · rw [coeff_X_mul]; exact ih j

end w_arith.V.EffectiveForm_1.Pol_100
