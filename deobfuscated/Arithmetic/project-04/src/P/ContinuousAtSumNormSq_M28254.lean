import P.ExteriorMaximumPrinciple_M36852
import P.DeterminantProductBound_M57140
import P.AnalyticAtOfNeZero_M58385

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace AnalyticMeasure_1

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem continuous_at_sum_norm_sq {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (sq_le_sum_norm_pow_sq f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem norm_sq_product_le_on_unit_circle {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖finite_complex_sum_1 T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [finite_complex_sum_1, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem analytic_family_growth_estimate_1 {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = sq_le_sum_norm_pow_sq f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (analytic_polynomial_condition_of_special_linear : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖finite_complex_sum_1 T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((continuous_at_sum_norm_sq hf).congr (he.mono fun _ h => h.symm)).pow k
  have noe_100 : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine exterior_maximum_principle (v := fun z => u z ^ k * ‖finite_complex_sum_1 T (m * k) z‖ ^ 2) (by positivity)
    (continuous_on_weighted_product hcont noe_100) (tendsto_weighted_product_zero noe_100) ?_ ?_ hs
  · intro z hz hpos hmax
    have h_loc_16434 : z ∉ T := fun h => by
      simp [finite_complex_sum_1, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z h_loc_16434
    have h_loc_8439 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact locally_constant_of_positive_local_max (k := k) hf (analytic_at_of_ne_zero h_loc_8439) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have h_loc_16434 : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z h_loc_16434) (hb z hz) k) (norm_sq_product_le_on_unit_circle hz) (by positivity)
      (by positivity)

end AnalyticMeasure_1

open AnalyticMeasure_1 in
theorem finite_exception_analytic_bound : exterior_growth_of_unit_circle_bound := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact hyperbolic_bound_nonneg _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine le_of_forall_pow_le_mul_pow (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := analytic_family_growth_estimate_1 hT hloc hnn hC analytic_polynomial_condition_of_special_linear hb k h1
  rw [finite_complex_sum_1, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
