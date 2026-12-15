module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem mea_100 (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (prime_measure_eq_3 : 0 ≤ δ') {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p (A m - C m)) ≤
      ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (com_125.mat_100 p g) (recursive_weight_bound (U i)) +
        δ' * (B * p * (rea_101 p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (rea_101 p) := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line
  obtain ⟨h_loc_6669, pairwise_disjoint_1, hUc, -, h_loc_15796⟩ := hU
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_measurable_15 : MeasurableSet (ima_100 p) := by rw [h_loc_18809]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ ima_100 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
  have h_loc_11894 : ∀ (γ : ℝ → ℝ≥0) μ, com_125.mat_100 p γ μ ≤ γ μ := by
    intro γ μ
    unfold com_125.mat_100
    by_cases h : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have length_condition : ∀ i μ, (recursive_weight_bound (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold recursive_weight_bound
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_loc_18809] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have scaled_observable_preserves_invariant_tensors : Measurable fun μ => (com_125.mat_100 p g μ : ℝ) := (hg.indicator h_measurable_15).coe_nnreal_real
  have h_measurable_48 : Measurable fun μ => (com_125.mat_100 p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_measurable_15).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (recursive_weight_bound (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_loc_6669 i)).coe_nnreal_real
  have iL : Integrable (fun μ => (com_125.mat_100 p g μ : ℝ) * (com_125.mat_100 p (A m - C m) μ : ℝ)) (rea_101 p) := by
    refine (integrable_const ((B : ℝ) * mem_top_of_mem_bot)).mono' (scaled_observable_preserves_invariant_tensors.mul h_measurable_48).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (com_125.mat_100 p g μ : ℝ) ≤ B := by exact_mod_cast (h_loc_11894 g μ).trans (hB μ)
    have h2 : (com_125.mat_100 p (A m - C m) μ : ℝ) ≤ mem_top_of_mem_bot := by
      exact_mod_cast (h_loc_11894 _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (com_125.mat_100 p g μ : ℝ) * (recursive_weight_bound (U i) μ : ℝ)) (rea_101 p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (scaled_observable_preserves_invariant_tensors.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (com_125.mat_100 p g μ : ℝ) ≤ B := by exact_mod_cast (h_loc_11894 g μ).trans (hB μ)
    exact mul_le_mul h1 (length_condition i μ) (by positivity) (by positivity)
  have key : ∀ μ, (com_125.mat_100 p g μ : ℝ) * (com_125.mat_100 p (A m - C m) μ : ℝ) ≤
      ∑ i, (indexed_profile_mass n U A C m i : ℝ) * ((com_125.mat_100 p g μ : ℝ) * (recursive_weight_bound (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ ima_100 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_loc_18809] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (indexed_profile_mass n U A C m j : ℝ) * ((com_125.mat_100 p g μ : ℝ) * (recursive_weight_bound (U j) μ : ℝ)) =
          (indexed_profile_mass n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [com_125.mat_100, Set.indicator_of_mem hμ, recursive_weight_bound, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (pairwise_disjoint_1 hj) h hi
          simp only [recursive_weight_bound, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (com_125.mat_100 p g μ : ℝ) * (com_125.mat_100 p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (indexed_profile_mass n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [indexed_profile_mass, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [h_loc_18809] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have h_loc_16098 := (hAC m x hxI).1
        have ho := h_loc_15796 (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [combined_weight_family, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub h_loc_16098, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((indexed_profile_mass n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp prime_measure_eq_3
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((indexed_profile_mass n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (indexed_profile_mass n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (indexed_profile_mass n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : com_125.mat_100 p g μ = 0 := by simp only [com_125.mat_100, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg prime_measure_eq_3 (by positivity)
  have coefficient_ring_hom_1 : Integrable (fun μ => ∑ i, (indexed_profile_mass n U A C m i : ℝ) *
      ((com_125.mat_100 p g μ : ℝ) * (recursive_weight_bound (U i) μ : ℝ))) (rea_101 p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold pri_101
  calc ∫ μ, (com_125.mat_100 p g μ : ℝ) * (com_125.mat_100 p (A m - C m) μ : ℝ) ∂rea_101 p
      ≤ ∫ μ, (∑ i, (indexed_profile_mass n U A C m i : ℝ) * ((com_125.mat_100 p g μ : ℝ) * (recursive_weight_bound (U i) μ : ℝ)) +
          δ' * (B * p)) ∂rea_101 p := integral_mono iL (coefficient_ring_hom_1.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add coefficient_ring_hom_1 (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end com_125.Cone.PrimeIntegrals_2
