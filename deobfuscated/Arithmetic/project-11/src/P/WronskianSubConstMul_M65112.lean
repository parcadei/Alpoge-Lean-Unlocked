module

public import P.FinitePlaceOrderPow_M64846

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

variable {k : Type} [Field k]

theorem wronskian_sub_const_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem wronskian_degree_bound {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * polynomial_pair_index f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := nat_degree_le_pair_index f g
  have hg := nat_degree_right_le_pair_index f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_sub_const_mul f g c] at hW ⊢
  have eva_108 : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have exists_weighted_homogeneous_monic_relation : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree eq_zero_of_rat_mul_integral, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree eva_108 exists_weighted_homogeneous_monic_relation
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem order_le_wronskian_order_add_one {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≤ finite_place_order v (2 * polynomial_pair_index f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := nat_degree_right_le_pair_index f g
    have hf := nat_degree_le_pair_index f g
    simp only [order_infty_eq_sub_nat_degree, projective_combination_infty_1]
    omega
  | coe v =>
    simp only [finite_place_order_eq_multiplicity, projective_combination_coe]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_const_mul f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem sum_projective_orders_bound {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) + 2 ≤ 2 * polynomial_pair_index f g + N.card := by
  have exists_weighted_homogeneous_monic_relation := wronskian_degree_bound hW
  have h₁ := sum_finite_place_order_le_degree hW (D := 2 * polynomial_pair_index f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => order_le_wronskian_order_add_one hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem eq_mul_variable_of_three_fixed_points {f g : k[X]} (hD : polynomial_pair_index f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, finite_place_order v 1 (projective_polynomial_combination v f g) ≠ 0) : g = f * X := by
  by_contra eva_108
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 eva_108
  have hf := nat_degree_le_pair_index f g
  have hg := nat_degree_right_le_pair_index f g
  have exists_weighted_homogeneous_monic_relation : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_finite_place_order_le_degree hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ finite_place_order v 2 (g - f * X) := by
    intro v wed_100
    have hv' := hfix v wed_100
    induction v using OnePoint.rec with
    | infty =>
      simp only [order_infty_eq_sub_nat_degree, projective_combination_infty_1] at hv' ⊢
      omega
    | coe v =>
      simp only [finite_place_order_eq_multiplicity, projective_combination_coe] at hv' ⊢
      have scaled_root_bound : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using scaled_root_bound
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
