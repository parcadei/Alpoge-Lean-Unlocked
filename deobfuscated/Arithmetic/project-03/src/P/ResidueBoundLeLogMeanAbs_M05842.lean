module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800
public import P.ComponentSizeEqFilterRatio_M90108

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicLogBound
open Finset Real
open scoped Classical

variable {Ω : Type}

theorem sum_pow_nat_abs_le (s : Finset ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r) := by
  have h_loc_17783 : ∀ t : Finset ℕ, ∑ n ∈ t, r ^ n ≤ 1 / (1 - r) := by
    intro t
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum t fun n _ => pow_nonneg h0 n
  have shear_error_le_max : ∀ t : Finset ℤ, (∀ j ∈ t, 0 ≤ j) ∨ (∀ j ∈ t, j < 0) →
      ∑ j ∈ t, r ^ j.natAbs ≤ 1 / (1 - r) := by
    intro t ht
    have hinj : ∀ x ∈ t, ∀ y ∈ t, x.natAbs = y.natAbs → x = y := by
      intro x hx y hy hxy
      rcases Int.natAbs_eq_natAbs_iff.1 hxy with h | h
      · exact h
      · rcases ht with ht | ht
        · have := ht x hx; have := ht y hy; omega
        · have := ht x hx; have := ht y hy; omega
    rw [← sum_image hinj]
    exact h_loc_17783 _
  rw [← sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)]
  have h2 : (2 : ℝ) / (1 - r) = 1 / (1 - r) + 1 / (1 - r) := by ring
  rw [h2]
  refine add_le_add (shear_error_le_max _ (Or.inl fun j hj => (mem_filter.1 hj).2)) (shear_error_le_max _ (Or.inr fun j hj => ?_))
  exact lt_of_not_ge (mem_filter.1 hj).2

theorem neg_mul_log_le_tangent (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) : negMulLog p ≤ -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
  have hqp : p * (q / p - 1) = q - p := by field_simp
  rw [negMulLog]
  nlinarith [h', hqp]

theorem sum_eq_sum_fiber_mass (μ : AdicLiftingConditions Ω) (J : Ω → ℤ) (f : ℤ → ℝ) :
    μ.adic_integral (fun ω => f (J ω)) = ∑ j ∈ μ.supp.image J, (μ.analytic_component_size fun ω => J ω = j) * f j := by
  unfold AdicLiftingConditions.adic_integral AdicLiftingConditions.analytic_component_size
  rw [← sum_fiberwise_of_maps_to (g := J) (t := μ.supp.image J) fun ω hω => mem_image_of_mem J hω]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext; simp) fun ω hω => ?_
  simp only [mem_filter] at hω
  simp only [hω.2]

theorem residue_bound_le_log_mean_abs (μ : AdicLiftingConditions Ω) (J : Ω → ℤ) (hμ : μ.adic_lifting_property) :
    μ.exists_uniform_residue_bound J ≤ 3 + Real.log (1 + μ.adic_integral fun ω => |(J ω : ℝ)|) := by
  set M := μ.adic_integral fun ω => |(J ω : ℝ)| with hM
  have first_period_eq : 0 ≤ M := sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  set r : ℝ := (M + 1) / (M + 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set q : ℤ → ℝ := fun j => r ^ j.natAbs / (2 * (M + 2)) with hq
  have h_mem_1226 : ∀ j, 0 < q j := fun j => by positivity
  set s := μ.supp.image J
  set p : ℤ → ℝ := fun j => μ.analytic_component_size fun ω => J ω = j with hp
  have hp0 : ∀ j, 0 ≤ p j := fun j => sum_nonneg fun ω _ => hμ.1 ω
  have he1 : μ.adic_integral (fun _ => (1 : ℝ)) = 1 := by
    simp only [AdicLiftingConditions.adic_integral, mul_one]
    exact hμ.2
  have h_mem_1249 : ∑ j ∈ s, p j = 1 := by
    rw [← he1, sum_eq_sum_fiber_mass μ J (fun _ => 1)]
    simp only [mul_one]
    rfl
  have h_le_8124 : ∑ j ∈ s, q j ≤ 1 := by
    rw [hq, ← sum_div, div_le_one (by positivity)]
    have := sum_pow_nat_abs_le s hr0.le hr1
    have h1r : 1 - r = 1 / (M + 2) := by rw [hr]; field_simp; ring
    rw [h1r] at this
    calc ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 / (M + 2)) := this
      _ = 2 * (M + 2) := by field_simp
  have h_loc_3603 : ∀ j, -Real.log (q j) = Real.log (2 * (M + 2)) + |(j : ℝ)| * Real.log (1 / r) := by
    intro j
    rw [hq]
    dsimp only
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have h_le_3545 : μ.exists_uniform_residue_bound J ≤ ∑ j ∈ s, p j * (-Real.log (q j)) := by
    rw [FiniteRealSums.entropy_eq_sum_neg_mul_log μ J (s := s) fun x hx => by simpa [s] using hx]
    calc ∑ j ∈ s, negMulLog (p j) ≤ ∑ j ∈ s, (-p j * Real.log (q j) + (q j - p j)) :=
          sum_le_sum fun j _ => neg_mul_log_le_tangent _ _ (hp0 j) (h_mem_1226 j)
      _ = ∑ j ∈ s, p j * (-Real.log (q j)) + (∑ j ∈ s, q j - ∑ j ∈ s, p j) := by
          rw [sum_add_distrib, sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith
  have h_loc_21451 : ∑ j ∈ s, p j * (-Real.log (q j)) = Real.log (2 * (M + 2)) + M * Real.log (1 / r) := by
    simp only [h_loc_3603, mul_add, sum_add_distrib, ← sum_mul, h_mem_1249, one_mul]
    congr 1
    rw [hM, sum_eq_sum_fiber_mass μ J (fun j => |(j : ℝ)|), sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h_le_1154 : Real.log (1 / r) ≤ 1 / (M + 1) := by
    have : 1 / r = (M + 2) / (M + 1) := by rw [hr]; field_simp
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (M + 2) / (M + 1) by positivity)
    have h' : (M + 2) / (M + 1) - 1 = 1 / (M + 1) := by field_simp; ring
    linarith
  have h_le_6871 : M * Real.log (1 / r) ≤ 1 := by
    calc M * Real.log (1 / r) ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left h_le_1154 first_period_eq
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have h_loc_5194 : Real.log (2 * (M + 2)) ≤ 2 + Real.log (1 + M) := by
    have h4 : 2 * (M + 2) ≤ 4 * (1 + M) := by linarith
    have := Real.log_le_log (by positivity) h4
    have finite_prime_condition_of_max_valuation_diff : Real.log (4 * (1 + M)) = Real.log 4 + Real.log (1 + M) :=
      Real.log_mul (by norm_num) (by positivity)
    have h_lt_43 : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have : 4 / Real.exp 1 < 4 / 2.7 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      linarith
    linarith
  linarith [h_le_3545, h_loc_21451]

end Corollaries_1.SumProduct_1.AdicLogBound
