module

public import P.UltraproductOrderHomTransfer_M96664

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions

def IntegralZeroSetBounds (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem IntegralZeroSetBounds.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : IntegralZeroSetBounds ν g m) (le : g' ≤ g) : IntegralZeroSetBounds ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem convolution_ico_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem IntegralZeroSetBounds.integral_zero_set_bounds_convolution {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : IntegralZeroSetBounds ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IntegralZeroSetBounds (μ ∗ ν) g m := fun a => by
  rw [convolution_ico_eq_lintegral]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem IntegralZeroSetBounds.integral_zero_bounds_convolution {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : IntegralZeroSetBounds ν (2 * c) m) :
    IntegralZeroSetBounds (ν ∗ mem_of_recursive_expansion (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, convolution_ico_eq_lintegral, mem_of_recursive_expansion, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def iterated_convolution (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iterated_convolution c n ∗ mem_of_recursive_expansion (c n * (1 / 2))

instance iterated_measure_is_probability (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (iterated_convolution c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := iterated_measure_is_probability c n; inferInstanceAs (IsProbabilityMeasure (iterated_convolution c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_loc_13151 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_loc_13151

theorem iterated_measure_zero_bounds (n : ℕ) : IntegralZeroSetBounds (iterated_convolution c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.integral_zero_bounds_convolution (pos n)).mono (h_loc_13151 n)

theorem integral_zero_set_tail_bound {n m : ℕ} (h : n ≤ m) : IntegralZeroSetBounds (iterated_convolution c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact iterated_measure_zero_bounds pos h_loc_13151 n
  | succ m _ ih => rw [iterated_convolution, Measure.conv_comm]; exact ih.integral_zero_set_bounds_convolution _
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
