module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.DisjointFamilyEstimate_M10878
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.ThetaIntervalEstimate_M67300
public import P.ProjectiveResidueFormBound_M04298
public import P.FamilyBoundSmul_M43210
public import P.DenMulMatrixEqOne_M29024
public import P.ExistsExponentialCountingParameters_M52070
public import P.ReduceLieEquationsNeZero_M28180
public import P.BoundedParameterSetOfLoc_M68071
public import P.WeightLeOfValuationLe_M20557

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrability_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : characteristic_locus → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : characteristic_locus → ZMod (p ^ n)}

section h_arg_4227

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem weighted_set_profile_eq_zero (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ ima_100 p) :
    weighted_set_profile U γ m μ = 0 := by
  simp [weighted_set_profile, recursive_weight_zero_off_support (hUI _) hμ]

theorem weighted_set_profile_integral (hW : pri_102) (h_loc_6669 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (weighted_set_profile U γ m μ : ℝ)) (rea_101 p) ∧
      prime_profile_value p (weighted_set_profile U γ m) = ∑ i, (γ m i : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) := by
  have he : (fun μ => (weighted_set_profile U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (recursive_weight_bound (U i) μ : ℝ) := by
    funext μ; simp [weighted_set_profile]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_recursive_weight hW (h_loc_6669 i) (hUI i)).const_mul _
  · unfold prime_profile_value
    rw [he, integral_finsetSum _ fun i _ => (integrable_recursive_weight hW (h_loc_6669 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem sum_fin_filter_lt_eq_range (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem piecewise_profile_error_bound (hW : pri_102) (h_loc_6669 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : nonnegative_function_family_bound n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ ima_100 p, piecewise_weighted_profile n U γ φ m μ + e * weighted_set_profile U γ m μ = C m μ) :
    paired_integrals_eq_diagonal p n C = paired_integrals_eq_diagonal p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * prime_profile_value p (weighted_set_profile U γ m) := by
  obtain ⟨h_measurable_34, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, prime_profile_value p (com_125.mat_100 p (C j)) = prime_profile_value p (com_125.mat_100 p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), prime_profile_value p (weighted_set_profile U γ m) + e * prime_profile_value p (weighted_set_profile U γ j) := by
    intro j
    have hf : (fun μ => (com_125.mat_100 p (C j) μ : ℝ)) = fun μ => ((com_125.mat_100 p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (weighted_set_profile U γ m μ : ℝ)) + e * (weighted_set_profile U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [piecewise_weighted_profile]
      · simp [com_125.mat_100, Set.indicator_of_notMem hμ, weighted_set_profile_eq_zero hUI γ _ hμ]
    have hi1 := integrable_local_mean_square (p := p) (h_measurable_34 j) (C := B) fun μ _ => hB j μ
    have norm_inv_two_mul_i_le_one : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (weighted_set_profile U γ m μ : ℝ)) (rea_101 p) :=
      integrable_finsetSum _ fun m _ => (weighted_set_profile_integral hW h_loc_6669 hUI γ m).1
    have h3 := (weighted_set_profile_integral hW h_loc_6669 hUI γ j).1.const_mul (e : ℝ)
    unfold prime_profile_value
    rw [hf]
    calc ∫ μ, ((com_125.mat_100 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (weighted_set_profile U γ m μ : ℝ) +
            e * (weighted_set_profile U γ j μ : ℝ)) ∂rea_101 p
        = ∫ μ, ((com_125.mat_100 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (weighted_set_profile U γ m μ : ℝ)) ∂rea_101 p +
            ∫ μ, e * (weighted_set_profile U γ j μ : ℝ) ∂rea_101 p := integral_add (hi1.add norm_inv_two_mul_i_le_one) h3
      _ = _ := by
        rw [integral_add hi1 norm_inv_two_mul_i_le_one, integral_finsetSum _ fun m _ => (weighted_set_profile_integral hW h_loc_6669 hUI γ m).1,
          integral_const_mul]
  unfold com_125.Cone.paired_integrals_eq_diagonal
  simp only [hj, Finset.sum_add_distrib, sum_fin_filter_lt_eq_range, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem mean_square_eq_scaled_profile (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ ima_100 p, c * weighted_set_profile U γ m μ = g μ) :
    prime_profile_value p (com_125.mat_100 p g) = c * prime_profile_value p (weighted_set_profile U γ m) := by
  have hf : (fun μ => (com_125.mat_100 p g μ : ℝ)) = fun μ => (c : ℝ) * (weighted_set_profile U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ, weighted_set_profile_eq_zero hUI γ _ hμ]
  unfold prime_profile_value
  rw [hf, integral_const_mul]

theorem weighted_profile_comparison (hW : pri_102) (h_loc_6669 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ ima_100 p, c * weighted_set_profile U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (h_le_3004 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) := by
  set w : ℝ → ℝ := fun μ => (com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have h_lt_729 : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator mea_101)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ ima_100 p
    · simp only [hw, com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, com_125.mat_100, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (com_125.mat_100 p g μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((recursive_weight_bound (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [hw]
      rw [show (com_125.mat_100 p g μ : ℝ) = g μ by simp [com_125.mat_100, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [weighted_set_profile, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, com_125.mat_100, Set.indicator_of_notMem hμ, recursive_weight_zero_off_support (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (recursive_weight_bound (U i) μ : ℝ) * w μ) (rea_101 p) := fun i =>
    integrable_of_measurable_bounded (p := p) ((measurable_coe_nnreal_real.comp (measurable_recursive_weight (h_loc_6669 i))).mul h_lt_729) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (weight_le_of_valuation_le hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold pri_101
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold prime_profile_value
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_recursive_weight hW (h_loc_6669 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have h_le_5281 := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [h_le_5281.1]
    simp only [hw, com_125.mat_100, Set.indicator_of_mem h_le_5281, recursive_weight_bound, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((h_le_3004 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

end h_arg_4227

end com_125.PrimeIntegrability_2
