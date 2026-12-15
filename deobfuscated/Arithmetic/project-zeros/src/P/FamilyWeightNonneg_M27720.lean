module

public import P.Core_M84332

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {ι : Type} [Fintype ι]

def family_weight_1 (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem family_weight_nonneg (f : ι → ℝ) : 0 ≤ family_weight_1 f := Real.sqrt_nonneg _

theorem family_weight_sq (f : ι → ℝ) : family_weight_1 f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem family_weight_le_of_mean_sq_le {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : family_weight_1 f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem family_weight_mono {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : family_weight_1 f ≤ family_weight_1 g :=
  family_weight_le_of_mean_sq_le (family_weight_nonneg g) <| (family_weight_sq g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem family_weight_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : family_weight_1 (fun _ : ι => c) = c := by
  rw [family_weight_1, Fintype.expect_const, Real.sqrt_sq hc]

theorem family_weight_nonneg_smul {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : family_weight_1 (fun i => c * f i) = c * family_weight_1 f := by
  simp_rw [family_weight_1, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem family_weight_add_le (f g : ι → ℝ) : family_weight_1 (fun i => f i + g i) ≤ family_weight_1 f + family_weight_1 g := by
  refine family_weight_le_of_mean_sq_le (add_nonneg (family_weight_nonneg f) (family_weight_nonneg g)) ?_
  have hc : 𝔼 i, f i * g i ≤ family_weight_1 f * family_weight_1 g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, family_weight_sq, family_weight_sq]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem family_weight_le_of_pointwise_error [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : family_weight_1 f ≤ family_weight_1 g + (c + family_weight_1 e) := by
  have := family_weight_add_le (fun _ : ι => c) e
  rw [family_weight_const hc] at this
  exact (family_weight_mono h₀ h).trans ((family_weight_add_le g _).trans (add_le_add_right this _))

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
