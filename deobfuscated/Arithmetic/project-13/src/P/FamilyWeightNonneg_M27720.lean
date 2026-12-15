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
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem family_weight_le_of_mean_sq_le {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : family_weight_1 f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem family_weight_mono {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : family_weight_1 f ≤ family_weight_1 g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem family_weight_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : family_weight_1 (fun _ : ι => c) = c := by
  rw [family_weight_1, Fintype.expect_const, Real.sqrt_sq hc]

theorem family_weight_nonneg_smul {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : family_weight_1 (fun i => c * f i) = c * family_weight_1 f := by
  simp only [family_weight_1, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem family_weight_add_le (f g : ι → ℝ) : family_weight_1 (fun i => f i + g i) ≤ family_weight_1 f + family_weight_1 g := by
  refine family_weight_le_of_mean_sq_le (add_nonneg (family_weight_nonneg f) (family_weight_nonneg g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ family_weight_1 f * family_weight_1 g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (family_weight_nonneg f) (family_weight_nonneg g))).2
    rw [mul_pow, family_weight_sq, family_weight_sq]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, family_weight_sq]
  linarith

theorem family_weight_le_of_pointwise_error [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : family_weight_1 f ≤ family_weight_1 g + (c + family_weight_1 e) :=
  calc family_weight_1 f ≤ family_weight_1 fun i => g i + (c + e i) := family_weight_mono h₀ h
    _ ≤ family_weight_1 g + family_weight_1 fun i => c + e i := family_weight_add_le _ _
    _ ≤ family_weight_1 g + (family_weight_1 (fun _ : ι => c) + family_weight_1 e) := by gcongr; exact family_weight_add_le _ _
    _ = family_weight_1 g + (c + family_weight_1 e) := by rw [family_weight_const hc]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
