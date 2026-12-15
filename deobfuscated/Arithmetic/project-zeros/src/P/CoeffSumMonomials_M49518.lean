module
public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.ring_lift_compatible.HomogeneousExpansion

variable {K : Type} [Field K]

theorem homogeneous_sum_succ (A B : K[X]) (c : ℕ → K) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), C (c i) * A ^ i * B ^ (n + 1 - 1 - i)
      = C (c 0) * B ^ n + A * ∑ i ∈ Finset.range n, C (c (i + 1)) * A ^ i * B ^ (n - 1 - i) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm (C (c 0) * B ^ n)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ]
    ring
  · simp

theorem coeff_sum_monomials_2 (a : ℕ → K) (δ m : ℕ) :
    (∑ r ∈ Finset.range δ, C (a r) * X ^ r).coeff m = if m < δ then a m else 0 := by
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]

theorem coefficients_zero_of_polynomial_sum_zero {A B : K[X]} (hAB : IsCoprime A B) {δ : ℕ} (hA : A.natDegree = δ)
    (hδ : 1 ≤ δ) : ∀ (n : ℕ) (c : ℕ → ℕ → K),
      ∑ r ∈ Finset.range δ, X ^ r * ∑ i ∈ Finset.range n, C (c r i) * A ^ i * B ^ (n - 1 - i) = 0 →
      ∀ r < δ, ∀ i < n, c r i = 0 := by
  have h_ne_zero_861 : A ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hA
    omega
  intro n
  induction n with
  | zero => intro c _ r _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro c h
    have key : (∑ r ∈ Finset.range δ, X ^ r *
        ∑ i ∈ Finset.range (n + 1), C (c r i) * A ^ i * B ^ (n + 1 - 1 - i))
        = B ^ n * ∑ r ∈ Finset.range δ, C (c r 0) * X ^ r
          + A * ∑ r ∈ Finset.range δ, X ^ r *
            ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i) := by
      calc _ = ∑ r ∈ Finset.range δ, (B ^ n * (C (c r 0) * X ^ r) + A * (X ^ r *
            ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i))) :=
            Finset.sum_congr rfl fun r _ => by rw [homogeneous_sum_succ A B (c r) n]; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [key] at h
    have hdvd : A ∣ B ^ n * ∑ r ∈ Finset.range δ, C (c r 0) * X ^ r :=
      ⟨-(∑ r ∈ Finset.range δ, X ^ r *
        ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i)), by linear_combination h⟩
    have hP : (∑ r ∈ Finset.range δ, C (c r 0) * X ^ r) = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt (hAB.pow_right.dvd_of_dvd_mul_left hdvd) ?_
      rw [Polynomial.degree_eq_natDegree h_ne_zero_861, hA, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sum_monomials_2 (fun r => c r 0) δ m, if_neg (by omega)]
    have h0 : ∀ r < δ, c r 0 = 0 := fun r hr => by
      have := coeff_sum_monomials_2 (fun r => c r 0) δ r
      rw [hP, coeff_zero, if_pos hr] at this
      exact this.symm
    rw [hP, mul_zero, zero_add] at h
    have hQ := (mul_eq_zero.mp h).resolve_left h_ne_zero_861
    intro r hr i hi
    cases i with
    | zero => exact h0 r hr
    | succ j => exact ih (fun r j => c r (j + 1)) hQ r hr j (by omega)

end ExtendedRiemannHypothesis_1.ring_lift_compatible.HomogeneousExpansion

namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {K : Type} [Field K]

theorem coeff_eq_zero_of_coprime_power_sum {F G : K[X]} (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) {n : ℕ}
    (c : Fin (polynomial_pair_index F G) → Fin n → K)
    (h : ∑ r : Fin (polynomial_pair_index F G), X ^ (r : ℕ) * ∑ i : Fin n, C (c r i) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0) : c = 0 := by
  let c' : ℕ → ℕ → K := fun r i =>
    if hr : r < polynomial_pair_index F G then if hi : i < n then c ⟨r, hr⟩ ⟨i, hi⟩ else 0 else 0
  have hc' : ∀ (r : Fin (polynomial_pair_index F G)) (i : Fin n), c' r i = c r i := fun r i => by simp [c']
  have h' : ∑ r ∈ Finset.range (polynomial_pair_index F G), X ^ r *
      ∑ i ∈ Finset.range n, C (c' r i) * G ^ i * F ^ (n - 1 - i) = 0 := by
    simp only [Finset.sum_range, hc']
    exact h
  suffices hz : ∀ r < polynomial_pair_index F G, ∀ i < n, c' r i = 0 by
    funext r i
    rw [← hc']
    exact hz r r.isLt i i.isLt
  rcases le_total F.natDegree G.natDegree with hle | hle
  · have hG : G.natDegree = polynomial_pair_index F G := (max_eq_right hle).symm
    exact HomogeneousExpansion.coefficients_zero_of_polynomial_sum_zero hFG.symm hG hδ n c' h'
  · have hF : F.natDegree = polynomial_pair_index F G := (max_eq_left hle).symm
    have h'' : ∑ r ∈ Finset.range (polynomial_pair_index F G), X ^ r *
        ∑ j ∈ Finset.range n, C (c' r (n - 1 - j)) * F ^ j * G ^ (n - 1 - j) = 0 := by
      rw [← h']
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show n - 1 - (n - 1 - j) = j by omega]
      ring
    intro r hr i hi
    have := HomogeneousExpansion.coefficients_zero_of_polynomial_sum_zero hFG hF hδ n (fun r j => c' r (n - 1 - j)) h'' r hr
      (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this

end ExtendedRiemannHypothesis_1.ring_lift_compatible
