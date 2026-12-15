module
public import P.FinitePlaceOrderPow_M64846

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

variable {k : Type} [Field k]

theorem wronskian_sub_const_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem wronskian_degree_bound {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * polynomial_pair_index f g := by
  have hf := nat_degree_le_pair_index f g
  have hg := nat_degree_right_le_pair_index f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (polynomial_pair_index f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr eq_zero_of_rat_mul_integral
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (polynomial_pair_index f g) = g.coeff (polynomial_pair_index f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ polynomial_pair_index f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = polynomial_pair_index f g ∨ polynomial_pair_index f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [wronskian_sub_const_mul]
  have := natDegree_wronskian_lt_add hW'
  rw [wronskian_sub_const_mul] at this
  omega

theorem order_le_wronskian_order_add_one {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≤ finite_place_order v (2 * polynomial_pair_index f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [projective_combination_infty_1, order_infty_eq_sub_nat_degree, order_infty_eq_sub_nat_degree]
    have h1 := wronskian_degree_bound hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := nat_degree_right_le_pair_index f g
    omega
  | coe c =>
    rw [projective_combination_coe, finite_place_order_eq_multiplicity, finite_place_order_eq_multiplicity]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_const_mul f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem sum_projective_orders_bound {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) + 2 ≤ 2 * polynomial_pair_index f g + N.card := by
  have exists_weighted_homogeneous_monic_relation := wronskian_degree_bound hW
  have hsum := sum_finite_place_order_le_degree hW (show (wronskian f g).natDegree ≤ 2 * polynomial_pair_index f g - 2 by omega) N
  have hle : ∑ v ∈ N, finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≤
      ∑ v ∈ N, (finite_place_order v (2 * polynomial_pair_index f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => order_le_wronskian_order_add_one hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem eq_mul_variable_of_three_fixed_points {f g : k[X]} (hD : polynomial_pair_index f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, finite_place_order v 1 (projective_polynomial_combination v f g) ≠ 0) : g = f * X := by
  have hf := nat_degree_le_pair_index f g
  have hg := nat_degree_right_le_pair_index f g
  rw [hD] at hf hg
  by_contra eva_108
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr eva_108
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have hle_118 : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ finite_place_order v 2 (g - f * X) := by
    intro v wed_100
    have hv' := hfix v wed_100
    induction v using OnePoint.rec with
    | infty =>
      rw [projective_combination_infty_1, order_infty_eq_sub_nat_degree] at hv'
      rw [order_infty_eq_sub_nat_degree]
      have := hle_118 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [projective_combination_coe, finite_place_order_eq_multiplicity] at hv'
      rw [finite_place_order_eq_multiplicity]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := sum_finite_place_order_le_degree hP (hle_118 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
