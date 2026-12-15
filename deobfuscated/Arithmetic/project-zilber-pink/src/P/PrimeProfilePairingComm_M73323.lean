module
public import P.ProjectiveScalarExtension_M37276

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeSampling
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime]

theorem prime_profile_pairing_comm_1 (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by
  unfold pri_101
  congr 1
  funext μ
  ring

theorem profile_pairing_smul_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : pri_101 p δ (t • γ) = t * pri_101 p δ γ := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem prime_profile_pairing_zero_1 (δ : ℝ → ℝ≥0) : pri_101 p δ 0 = 0 := by
  unfold pri_101
  simp

theorem measurable_bounded_weighted_sum {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, measurable_bounded_on_fundamental_interval p (f q)) :
    measurable_bounded_on_fundamental_interval p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact measurable_bounded_on_fundamental_interval.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem prime_profile_pairing_weighted_sum {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, measurable_bounded_on_fundamental_interval p (f q))
    {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) :
    pri_101 p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * pri_101 p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using prime_profile_pairing_zero_1 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, measurable_bounded_on_fundamental_interval p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [prime_profile_pairing_add_right_1 (hq'.smul (w q)) (measurable_bounded_weighted_sum t _ fun r hr => (ht r hr).smul (w r)) hδ, profile_pairing_smul_right,
      ih ht]

end com_125.Cone.PrimeSampling
