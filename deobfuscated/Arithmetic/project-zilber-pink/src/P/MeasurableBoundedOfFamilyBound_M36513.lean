module
public import P.ProjectiveResidueFormBound_M04298
public import P.ObservableWeightNonneg_M94598
public import P.SumFiltrationIncrementsCongr_M91076
public import P.UniformizationOfBasisImages_M73033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeProfilePairing
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem measurable_recursive_weight_bound {U : Set ℝ} (hU : MeasurableSet U) : Measurable (recursive_weight_bound U) :=
  measurable_real_toNNReal.indicator hU

theorem recursive_weight_le_upper {U : Set ℝ} {lo hi : ℝ} (h_arg_13891 : U ⊆ Set.Icc lo hi) (μ : ℝ) : recursive_weight_bound U μ ≤ hi.toNNReal := by
  unfold recursive_weight_bound
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (h_arg_13891 h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem family_bound_of_antitone {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (h_arg_13891 : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (period_pairing_add_left_1 : ∀ i, f (i + 1) ≤ f i) (eq_zero_of_rat_mul_integral : ∀ i, n ≤ i → f i = 0) :
    nonnegative_function_family_bound n fun i => f i • recursive_weight_bound U := by
  refine ⟨fun i => (measurable_recursive_weight_bound hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * recursive_weight_bound U μ ≤ 1 * recursive_weight_bound U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact recursive_weight_le_upper h_arg_13891 μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (period_pairing_add_left_1 i) (by positivity)
  · funext μ
    simp [eq_zero_of_rat_mul_integral i hi']

theorem sum_range_step {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem prime_profile_pairing_comm_1 [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by
  unfold pri_101
  simp only [mul_comm]

theorem measurable_bounded_of_family_bound {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold com_125.mat_100
  by_cases h : μ ∈ ima_100 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem pairing_convex_combination {x y z : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) (hy : nonnegative_function_family_bound n y) (hz : nonnegative_function_family_bound n z)
    (θ : ℝ≥0) : sum_100 p n (θ • x + y) z = θ * sum_100 p n x z + sum_100 p n y z := by
  unfold sum_100
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : com_125.mat_100 p ((θ • x + y) i) = θ • com_125.mat_100 p (x i) + com_125.mat_100 p (y i) := by
    unfold com_125.mat_100
    funext μ
    by_cases h : μ ∈ ima_100 p <;> simp [h]
  have h_le_4905 : measurable_bounded_on_fundamental_interval p (θ • com_125.mat_100 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := measurable_bounded_of_family_bound (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, prime_profile_pairing_comm_1, prime_profile_pairing_add_right_1 h_le_4905 (measurable_bounded_of_family_bound hy i) (measurable_bounded_of_family_bound hz i), prime_profile_pairing_comm_1,
    prime_profile_pairing_comm_1 (com_125.mat_100 p (z i)) (com_125.mat_100 p (y i))]
  congr 1
  unfold pri_101
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end com_125.PrimeProfilePairing
