import P.PullbackLinearOperator_M34589
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M54411

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem mul_alternating_sum_eq_sub_pow {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_shift_eq_sub_pow {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * witt_vector_shift n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := mul_alternating_sum_eq_sub_pow (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem witt_remainder_pow_coeff_zero {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : MultivariatePolynomial_2.MultivariateRelations_1.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have ten_101 : ∀ m : ℕ, MultivariatePolynomial_2.MultivariateRelations_1.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact MultivariatePolynomial_2.MultivariateRelations_1.Z.mul ih h1
  exact ten_101 n j hj

theorem truncate_witt_shift_eq_teichmuller_pow {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * witt_vector_shift n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_remainder_pow_coeff_zero n D hj
  rw [witt_shift_eq_sub_pow, map_sub, hz, map_zero, sub_zero]

theorem witt_coeff_condition_shift {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m D) : MultivariatePolynomial_2.witt_coefficient_condition Φ ((n : ℤ) - 1) m (witt_vector_shift n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller h0
  have hs : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exi_106
  have hneg : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (-1 : WittVector p S) := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := Φ) (m := m)).exi_106
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ideal_morphism_transport (by omega)

end Inverse

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
