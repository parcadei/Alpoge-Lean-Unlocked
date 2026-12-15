import P.EventuallyBoundedOfContinuousExtension_M06298
import P.EventuallyBoundedSumOfDiscriminantZero_M73893

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open MeasurableContinuousMaps directional_order_condition in
theorem finsupp_measure_analytic_condition : analytic_differential_condition_81 := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => sum_fiber_multiplicity_eq_degree sh hC h hb⟩
  have int_109 := finite_univariate_zero_set hC.1
  have hβ : ∀ i b, β i = some b → b ∈ int_109.toFinset := fun i b hb => int_109.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset int_109.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone int_109.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := bounded_logarithmic_remainder A (-∑ i, a i) int_109
    (fun b hb => int_109.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x)
    (fun K hK hd => exists_uniform_fiber_sum_bound sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [meromorphic_factor, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        eventually_bounded_sum_of_discriminant_zero h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [meromorphic_factor, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        eventually_bounded_sum_of_discriminant_zero h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (constant_fin_one_eq_self s ▸ h0)
  rwa [constant_fin_one_eq_self, ← radical_certificate_eq_norm_sq] at h1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
