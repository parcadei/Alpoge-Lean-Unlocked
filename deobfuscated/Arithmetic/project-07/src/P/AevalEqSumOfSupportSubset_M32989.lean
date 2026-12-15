module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial Filter Topology

namespace MvPolynomialTotalDegree_1

theorem aeval_eq_sum_of_support_subset (g : BinaryPolynomial_1) (u v : ℝ) :
    aeval ![u, v] g = ∑ m ∈ g.support, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two]

theorem eval_weight_component (g : BinaryPolynomial_1) (lam ν : ℚ) (x : ℝ) :
    Polynomial.aeval x (divided_difference_bound g lam ν) =
      ∑ m ∈ g.support.filter (fun m => wt lam m = ν), (g.coeff m : ℝ) * x ^ m 0 := by
  simp [divided_difference_bound, map_sum, Polynomial.aeval_monomial]

theorem cast_monomial_weight (lam : ℚ) (m : Fin 2 →₀ ℕ) : ((wt lam m : ℚ) : ℝ) = (lam : ℝ) * m 0 + m 1 := by
  simp only [wt]; push_cast; ring

theorem monomial_rpow_eq_weight {v : ℝ} (wed_100 : 0 < v) (lam : ℚ) (m : Fin 2 →₀ ℕ) :
    (v ^ (lam : ℝ)) ^ m 0 * v ^ m 1 = v ^ ((wt lam m : ℚ) : ℝ) := by
  rw [cast_monomial_weight, Real.rpow_add wed_100, Real.rpow_mul_natCast wed_100.le, Real.rpow_natCast]

theorem weighted_monomial_rescale {v : ℝ} (wed_100 : 0 < v) (u : ℝ) {lam ν : ℚ} {m : Fin 2 →₀ ℕ} (h : wt lam m = ν) :
    v ^ (ν : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0 = u ^ m 0 * v ^ m 1 := by
  have hp : 0 < (v ^ (lam : ℝ)) ^ m 0 := pow_pos (Real.rpow_pos_of_pos wed_100 _) _
  rw [← h, ← monomial_rpow_eq_weight wed_100, div_pow]
  field_simp

theorem monomial_abs_le_weight_power {u v A : ℝ} (wed_100 : 0 < v) {lam : ℚ} (hu : |u| ≤ A * v ^ (lam : ℝ))
    (m : Fin 2 →₀ ℕ) :
    |u ^ m 0 * v ^ m 1| ≤ |A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ) := by
  have hl : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos wed_100 _
  have hA : 0 ≤ A := by
    by_contra hA
    have : A * v ^ (lam : ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 hA) hl
    linarith [abs_nonneg u]
  rw [← monomial_rpow_eq_weight wed_100, abs_mul, abs_pow, abs_pow, abs_of_pos wed_100, abs_of_nonneg hA, ← mul_assoc,
    ← mul_pow]
  gcongr

theorem exponential_growth_estimate_1 (g : BinaryPolynomial_1) (lam ν : ℚ) (A ε : ℝ) (hε : 0 < ε)
    (hwt : ∀ m ∈ g.support, wt lam m ≤ ν) :
    ∀ᶠ v : ℝ in atTop, ∀ m ∈ g.support.filter (fun m => wt lam m ≠ ν),
      (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) ≤ ε := by
  refine (eventually_all_finset _).2 fun m hm => ?_
  have hlt : wt lam m < ν :=
    lt_of_le_of_ne (hwt m (Finset.mem_filter.1 hm).1) (Finset.mem_filter.1 hm).2
  have hd : 0 < (ν : ℝ) - ((wt lam m : ℚ) : ℝ) := by
    rw [sub_pos]; exact_mod_cast hlt
  have ht := (tendsto_rpow_neg_atTop hd).const_mul (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iic_mem_nhds hε)] with v wed_100
  simpa [neg_sub] using wed_100

end MvPolynomialTotalDegree_1

open MvPolynomialTotalDegree_1 in
theorem polynomial_values_condition_valid : weighted_leading_part_asymptotic := by
  classical
  intro g lam ν A η hwt hη
  set L := g.support.filter (fun m => wt lam m ≠ ν) with hL
  set ε : ℝ := η / (L.card + 1) with h_arg_3884
  have hε : 0 < ε := by positivity
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 (exponential_growth_estimate_1 g lam ν A ε hε hwt)
  refine ⟨max c₀ 1, le_max_right _ _, fun u v hu wed_100 => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) wed_100
  have height_cons_one_le_sum : 0 < v := by linarith
  have h_loc_18716 := hc₀ v (le_trans (le_max_left _ _) wed_100.le)
  have hdiff : aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (divided_difference_bound g lam ν) =
      ∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
    rw [aeval_eq_sum_of_support_subset, eval_weight_component,
      ← Finset.sum_filter_add_sum_filter_not g.support (fun m => wt lam m = ν), Finset.mul_sum]
    have htop : ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          v ^ (ν : ℝ) * ((g.coeff m : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0)
        = ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← weighted_monomial_rescale height_cons_one_le_sum u (Finset.mem_filter.1 hm).2]
      ring
    rw [htop]
    ring
  rw [hdiff]
  have h_loc_5629 : ∀ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| ≤ ε * v ^ (ν : ℝ) := by
    intro m hm
    have hb := h_loc_18716 m hm
    have hsplit : v ^ ((wt lam m : ℚ) : ℝ) = v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
      rw [← Real.rpow_add height_cons_one_le_sum]; ring_nf
    have hpos : 0 ≤ v ^ (((wt lam m : ℚ) : ℝ) - ν) := (Real.rpow_pos_of_pos height_cons_one_le_sum _).le
    have h_le_7286 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos height_cons_one_le_sum _).le
    calc |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
        = |(g.coeff m : ℝ)| * |u ^ m 0 * v ^ m 1| := abs_mul _ _
      _ ≤ |(g.coeff m : ℝ)| * (|A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (monomial_abs_le_weight_power height_cons_one_le_sum hu m) (abs_nonneg _)
      _ ≤ (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
          rw [hsplit]; nlinarith [mul_nonneg hpos h_le_7286]
      _ ≤ ε * v ^ (ν : ℝ) := mul_le_mul_of_nonneg_right hb h_le_7286
  calc |∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
      ≤ ∑ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ L, ε * v ^ (ν : ℝ) := Finset.sum_le_sum h_loc_5629
    _ = L.card * ε * v ^ (ν : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ η * v ^ (ν : ℝ) := by
        have h_le_7286 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos height_cons_one_le_sum _).le
        have hc : (L.card : ℝ) * ε ≤ η := by
          rw [h_arg_3884, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hc h_le_7286

end w_arith.Deduction_1.BinaryValues_1
