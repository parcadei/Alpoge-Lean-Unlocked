import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.AnalyticOrderNeTop_M08201

namespace Deduction_1
namespace Core
namespace DirichletSeries

open Complex Filter Topology Metric

private lemma analytic_order_nat_prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) z = ∑ j ∈ S, analyticOrderNatAt (F j) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, h1]
  | insert a S ha ih =>
    have hFa : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a S)
    have h_mem_2241 : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have h_ne_zero_701 : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have h_ne_zero_1174 : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have h_loc_13041 : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => h_mem_2241 j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr h_ne_zero_1174
    have h_loc_24996 : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [h_loc_24996, analyticOrderNatAt_mul (hFa.analyticAt z) (h_loc_13041.analyticAt z)
      (Deduction_1.Core.is_admissible_height_set.analytic_order_ne_top (F a) hFa s₀ h_ne_zero_701 z)
      (Deduction_1.Core.is_admissible_height_set.analytic_order_ne_top _ h_loc_13041 s₀ hP0 z), ih h_mem_2241 h_ne_zero_1174, Finset.sum_insert ha]

private lemma support_order_mul_subset_zeros (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem weighted_zero_sum_of_product {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    weighted_functional (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, weighted_functional (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (support_order_mul_subset_zeros (F j) g)] at h1
  have integral_polynomial_relation_holds : ∀ j ∈ S, weighted_functional (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold weighted_functional
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (support_order_mul_subset_zeros (F j) g)
  have hP : weighted_functional (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold weighted_functional
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (support_order_mul_subset_zeros _ g)
  rw [hP]
  have h_loc_24305 : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [analytic_order_nat_prod S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [h_loc_24305, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (integral_polynomial_relation_holds j hj).symm)

end DirichletSeries
end Core
end Deduction_1
