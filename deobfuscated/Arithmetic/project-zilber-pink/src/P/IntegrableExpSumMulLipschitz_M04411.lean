module

public import P.TruncatedWeightedSumExp_M87307

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology analytic_function_regularity

theorem integrable_exp_sum_mul_lipschitz {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrable_on_exp_shift hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem exp_transform_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    translated_weight_sum a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, translated_weight_sum a r (D i) t := by
  unfold translated_weight_sum
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_exp_sum_mul_lipschitz hr (hD i) ht

theorem truncated_weighted_sum_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    truncated_weighted_sum (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, truncated_weighted_sum (a i) X := by
  unfold truncated_weighted_sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem weighted_sequence_sum_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    weighted_sequence_sum (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, weighted_sequence_sum (a i) (α i) t := by
  unfold weighted_sequence_sum
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_normalized_truncated_sum (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [truncated_weighted_sum_finset_sum, Finset.sum_mul, Finset.sum_sub_distrib]

end com_125
