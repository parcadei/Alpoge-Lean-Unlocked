module
public import P.ExistsEventuallyZeroProfileMass_M12837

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

theorem local_family_sum_bound (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : local_family_condition p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
  have : IsFiniteMeasure (rea_101 p) := by
    constructor
    unfold rea_101
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨h_loc_6669, pairwise_disjoint_1, hUc, h_mem_1589, -⟩ := hU
  have hUI : ∀ i, U i ⊆ ima_100 p := fun i => hUc ▸ Set.subset_iUnion U i
  have h_loc_7893 : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := h_mem_1589 i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨h_measurable_7, ⟨mem_top_of_mem_bot, hBA⟩, -, -⟩ := hA
  obtain ⟨mem_of_coeff_mem, ⟨bounded_presentation_embedding, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (rea_101 p) := by
    intro m i
    obtain ⟨M, hM⟩ := h_loc_7893 i
    refine (integrable_const (((mem_top_of_mem_bot : ℝ) + bounded_presentation_embedding) * M)).mono'
      (((h_measurable_7 m).coe_nnreal_real.sub (mem_of_coeff_mem m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (h_loc_6669 i) fun μ hμ => ?_)
    obtain ⟨hμ0, h_loc_18298⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (mem_top_of_mem_bot : ℝ) + bounded_presentation_embedding := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ mem_top_of_mem_bot := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ bounded_presentation_embedding := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have le_one_sub_inv_mul : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 h_loc_18298 hμ0.le (by positivity)
  have h_loc_8839 : ∀ m ∈ Finset.range n, ∀ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold pri_101
    rw [← integral_const_mul, ← integral_indicator (h_loc_6669 i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (h_loc_6669 i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((h_loc_7893 i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (indexed_profile_mass n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (indexed_profile_mass_mul_le_sub (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (indexed_profile_mass n U A C m i : ℝ) * (μ * μ) = (indexed_profile_mass n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂rea_101 p :=
        Finset.sum_le_sum fun q hq => h_loc_8839 q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype h_loc_6669 pairwise_disjoint_1 fun i => hgi m i, hUc]

end com_125.Cone.PrimeIntegrals_2
