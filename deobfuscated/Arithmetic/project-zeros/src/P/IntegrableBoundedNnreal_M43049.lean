module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.IntegrableIndex
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem sum_truncated_differences_eq (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem sum_balanced_rectangle (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [sum_truncated_differences_eq r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem int_103 {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (rea_101 p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem local_mean_square_fixed {g : ℝ → ℝ≥0} (hf : SupportedCountingFunction p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    com_125.mat_100 p g = g := by
  funext μ
  unfold com_125.mat_100
  by_cases h : μ ∈ ima_100 p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.index_compatibility μ fun hμ => h (hf.icc_subset_admissible hμ)
    simp [Set.indicator, h, hg μ h0]

theorem singleton_filtration_diagonal_pairing (hf : SupportedCountingFunction p n ϖ f) : sign_weight p n (WeightedColumnData r f) = 5 * r * (r + 1) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) := by
  classical
  have h_le_4108 : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (WeightedColumnData r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have h_le_6811 : ∀ j : ℕ, Measurable (algebraic_independent_of_adjoin_eq_top f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have h_loc_6340 : ∀ (i : Fin (r + 1)) (j : ℕ), com_125.mat_100 p (WeightedColumnData r f i j) = WeightedColumnData r f i j := fun i j =>
    local_mean_square_fixed hf fun μ h0 => by simp [WeightedColumnData, h0]
  have combine_polynomial_atlases : ∀ j : ℕ, com_125.mat_100 p (algebraic_independent_of_adjoin_eq_top f j) = algebraic_independent_of_adjoin_eq_top f j := fun j =>
    local_mean_square_fixed hf fun μ h0 => by simp [algebraic_independent_of_adjoin_eq_top, h0]
  have h_le_1328 : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (WeightedColumnData r f i j μ : ℝ)) (rea_101 p) :=
    fun i j => int_103 (h_le_4108 i j) (6 * r) fun μ => by
      unfold WeightedColumnData
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have h_loc_16411 : ∀ j : ℕ, Integrable (fun μ => (algebraic_independent_of_adjoin_eq_top f j μ : ℝ)) (rea_101 p) :=
    fun j => int_103 (h_le_6811 j) 1 fun μ => by unfold algebraic_independent_of_adjoin_eq_top; split_ifs <;> simp
  have hL : sign_weight p n (WeightedColumnData r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (WeightedColumnData r f i j μ : ℝ) ∂rea_101 p := by
    simp only [sign_weight, com_125.Cone.paired_integrals_eq_diagonal, h_loc_6340]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h_le_1328 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h_le_1328 i j]
    rfl
  have hR : com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) =
      ∫ μ, ∑ j ∈ Finset.range n, (algebraic_independent_of_adjoin_eq_top f j μ : ℝ) ∂rea_101 p := by
    simp only [com_125.Cone.paired_integrals_eq_diagonal, combine_polynomial_atlases]
    rw [integral_finsetSum _ fun j _ => h_loc_16411 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have height_bihomogeneous_le : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (WeightedColumnData r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (WeightedColumnData r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [WeightedColumnData, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [WeightedColumnData, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (algebraic_independent_of_adjoin_eq_top f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (algebraic_independent_of_adjoin_eq_top f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [algebraic_independent_of_adjoin_eq_top, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [algebraic_independent_of_adjoin_eq_top, Finset.mem_range.mp hj] : (algebraic_independent_of_adjoin_eq_top f j μ : ℝ) = 1)]
    simp
  simp only [height_bihomogeneous_le, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    sum_balanced_rectangle r (f μ)]
  push_cast
  ring

end ExtendedRiemannHypothesis_1.IsSaturated_1.IntegrableIndex
