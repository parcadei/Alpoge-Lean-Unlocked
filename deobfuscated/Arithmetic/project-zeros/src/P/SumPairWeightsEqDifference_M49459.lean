module

public import Mathlib

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.FiniteEnumeration_15

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_pi_mul_prod (t : ι → Finset α) (p g : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∏ k, g k (c k) =
      ∏ k, ∑ o ∈ t k, p k o * g k o := by
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib.symm

theorem sum_pair_weights_eq_difference (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) :
    ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := by
  have h := sum_pi_mul_prod t p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hp1] at h
  exact h

theorem sum_product_marginal (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (i : ι) (f : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * f (c i) = ∑ o ∈ t i, p i o * f o := by
  have h := sum_pi_mul_prod t p (fun k o => if k = i then f o else 1)
  have e1 : ∀ c : ι → α, (∏ k, (if k = i then f (c k) else 1)) = f (c i) := fun c => by
    simp [Finset.prod_ite_eq']
  simp only [e1] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk, hp1]
  · simp

theorem weighted_pair_sum_factor (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) {i l : ι} (intermediate_valuation_condition_holds_2 : i ≠ l) (f h : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (f (c i) * h (c l)) =
      (∑ o ∈ t i, p i o * f o) * ∑ o ∈ t l, p l o * h o := by
  have H := sum_pi_mul_prod t p
    (fun k o => (if k = i then f o else 1) * (if k = l then h o else 1))
  have e1 : ∀ c : ι → α, (∏ k, ((if k = i then f (c k) else 1) * (if k = l then h (c k) else 1))) =
      f (c i) * h (c l) := fun c => by
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  simp only [e1] at H
  rw [H, Fintype.prod_eq_mul i l intermediate_valuation_condition_holds_2]
  · simp [intermediate_valuation_condition_holds_2, intermediate_valuation_condition_holds_2.symm]
  · intro k hk
    simp [hk.1, hk.2, hp1]

theorem product_weight_first_moment (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (a : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, a i (c i) = ∑ i, ∑ o ∈ t i, p i o * a i o := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_product_marginal t p hp1 i (a i)

theorem product_weight_mixed_moment (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) (a b : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      (∑ i, ∑ o ∈ t i, p i o * a i o) * (∑ l, ∑ o ∈ t l, p l o * b l o) -
        ∑ i, (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) +
        ∑ i, ∑ o ∈ t i, p i o * (a i o * b i o) := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ c : ι → α, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      ∑ i, ∑ l, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := fun c => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have key : ∀ i l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) =
      (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t l, p l o * b l o) +
        (if i = l then ∑ o ∈ t i, p i o * (a i o * b i o) -
          (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) else 0) := by
    intro i l
    by_cases intermediate_valuation_condition_holds_2 : i = l
    · subst intermediate_valuation_condition_holds_2
      rw [if_pos rfl, sum_product_marginal t p hp1 i (fun o => a i o * b i o)]
      ring
    · rw [if_neg intermediate_valuation_condition_holds_2, add_zero, weighted_pair_sum_factor t p hp1 intermediate_valuation_condition_holds_2 (a i) (b l)]
  calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l))
      = ∑ i, ∑ l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := by
        rw [Finset.sum_congr rfl fun c _ => parabolic_lie_automorphism_exp_of_nilpotent_ad c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_sub_distrib, Finset.sum_mul_sum]
        ring

theorem sum_mul_sum_comm {γ β : Type*} (s : Finset γ) (A : Finset β) (P : γ → ℝ)
    (f : β → γ → ℝ) : ∑ c ∈ s, P c * ∑ x ∈ A, f x c = ∑ x ∈ A, ∑ c ∈ s, P c * f x c := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_weight_mul_left {γ : Type*} (s : Finset γ) (P : γ → ℝ) (L : ℝ) (f : γ → ℝ) :
    ∑ c ∈ s, P c * (L * f c) = L * ∑ c ∈ s, P c * f c := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ExtendedRiemannHypothesis_1.IntegrableSums.FiniteEnumeration_15
