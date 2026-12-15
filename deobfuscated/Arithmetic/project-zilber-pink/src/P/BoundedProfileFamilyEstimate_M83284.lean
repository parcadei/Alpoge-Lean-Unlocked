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

theorem bounded_profile_family_estimate (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {mem_top_of_mem_bot : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ mem_top_of_mem_bot)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (prime_measure_eq_3 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (congruent_one_pow : ε ≤ 1) :
    (1 - 4 * n * ε) * pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) ≤
      ∑ i, (indexed_profile_mass n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2) * (rea_101 p).real Set.univ) := by
  classical
  obtain ⟨h_loc_6669, pairwise_disjoint_1, hUc, -, h_loc_15796⟩ := hU
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_measurable_15 : MeasurableSet (ima_100 p) := by rw [h_loc_18809]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ ima_100 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_loc_11796 : (0 : ℝ) ≤ mem_top_of_mem_bot := mem_top_of_mem_bot.2
  set w : ι → ℝ := fun i => (indexed_profile_mass n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (recursive_weight_bound (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (com_125.mat_100 p (ρ j m) μ : ℝ) * (com_125.mat_100 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + mem_top_of_mem_bot) ∧ f μ ≤ mem_top_of_mem_bot * p := by
    intro μ
    by_cases hμ : μ ∈ ima_100 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_loc_18809] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [recursive_weight_bound, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (pairwise_disjoint_1 hk) h hi
          simp only [recursive_weight_bound, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : indexed_profile_mass n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [indexed_profile_mass, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have exists_norm_reduction : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, indexed_profile_mass, hm, ↓reduceIte, NNReal.coe_iInf]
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
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have rea_104 : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := h_loc_15796 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [combined_weight_family, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have h_lt_976 : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have h_lt_505 : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ mem_top_of_mem_bot := by
        have h1 : (A m μ : ℝ) ≤ mem_top_of_mem_bot := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have h_loc_5728 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have h_le_4320 : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 h_le_4320 h_lt_505
      · have h_lt_1184 : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (h_lt_976.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right rea_104 h_loc_5728
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * mem_top_of_mem_bot :=
              add_le_add (mul_le_mul_of_nonneg_left exists_norm_reduction (hr0 i)) (mul_le_mul_of_nonneg_left hAB prime_measure_eq_3)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * mem_top_of_mem_bot := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * mem_top_of_mem_bot := by
              linarith [mul_le_mul_of_nonneg_left h_lt_1184 prime_measure_eq_3]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + mem_top_of_mem_bot) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * mem_top_of_mem_bot :=
              mul_le_mul (h_lt_976.trans hμp) hAB h_loc_5728 (by linarith)
          _ = mem_top_of_mem_bot * p := by ring
    · have eq_zero_of_rat_mul_integral : f μ = 0 := by simp only [hf, com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [recursive_weight_bound, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [eq_zero_of_rat_mul_integral, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (rea_101 p) := by
    constructor
    unfold rea_101
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have matrix_coordinate_polynomial_of_nondegenerate : Measurable f :=
    (((hρ j m).1.indicator h_measurable_15).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_measurable_15).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (recursive_weight_bound (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_loc_6669 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (recursive_weight_bound (U i) μ : ℝ)) (rea_101 p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold recursive_weight_bound
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_loc_18809] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have h_loc_19458 : ∀ i, Integrable (fun μ => w i * (r i * (recursive_weight_bound (U i) μ : ℝ))) (rea_101 p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have coefficient_ring_hom_1 : Integrable s (rea_101 p) := integrable_finsetSum _ fun i _ => h_loc_19458 i
  have h_loc_19442 : Integrable f (rea_101 p) := by
    refine (integrable_const ((mem_top_of_mem_bot : ℝ) * p)).mono' matrix_coordinate_polynomial_of_nondegenerate.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((exists_ad_nilpotent_eigenvector_of_row_pairings μ).1.trans (exists_ad_nilpotent_eigenvector_of_row_pairings μ).2.1)]
    exact (exists_ad_nilpotent_eigenvector_of_row_pairings μ).2.2.2
  set M : ℝ := (rea_101 p).real Set.univ with hM
  have first_period_eq : 0 ≤ M := measureReal_nonneg
  have hL : pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) = ∫ μ, f μ ∂rea_101 p := rfl
  have hS : ∫ μ, s μ ∂rea_101 p = ∑ i, w i * (r i * prime_profile_value p (recursive_weight_bound (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => h_loc_19458 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have special_linear : ∫ μ, s μ ∂rea_101 p ≤ ∫ μ, f μ ∂rea_101 p := integral_mono coefficient_ring_hom_1 h_loc_19442 fun μ => (exists_ad_nilpotent_eigenvector_of_row_pairings μ).2.1
  have h_loc_3728 : ∫ μ, f μ ∂rea_101 p ≤ ∫ μ, s μ ∂rea_101 p + δ' * (p ^ 2 + mem_top_of_mem_bot) * M := by
    have : ∫ μ, f μ ∂rea_101 p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + mem_top_of_mem_bot)) ∂rea_101 p :=
      integral_mono h_loc_19442 (coefficient_ring_hom_1.add (integrable_const (δ' * (p ^ 2 + mem_top_of_mem_bot)))) fun μ => (exists_ad_nilpotent_eigenvector_of_row_pairings μ).2.2.1
    rw [integral_add coefficient_ring_hom_1 (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have h_loc_12512 : ∫ μ, f μ ∂rea_101 p ≤ mem_top_of_mem_bot * p * M := by
    have := integral_mono h_loc_19442 (integrable_const ((mem_top_of_mem_bot : ℝ) * p)) fun μ => (exists_ad_nilpotent_eigenvector_of_row_pairings μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂rea_101 p := integral_nonneg fun μ => (exists_ad_nilpotent_eigenvector_of_row_pairings μ).1
  have hsum : ∑ i, (indexed_profile_mass n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂rea_101 p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂rea_101 p with h_loc_21268
  set S := ∫ μ, s μ ∂rea_101 p with h_loc_17124
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * mem_top_of_mem_bot * p ^ 2 * M * δ' := by
    have hSp : S ≤ mem_top_of_mem_bot * p ^ 2 * M := by
      have : mem_top_of_mem_bot * p * M ≤ mem_top_of_mem_bot * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this h_loc_11796
        exact mul_le_mul_of_nonneg_right this first_period_eq
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + mem_top_of_mem_bot) * M ≤ (1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + mem_top_of_mem_bot ≤ (1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) := by
      have : (mem_top_of_mem_bot : ℝ) ≤ mem_top_of_mem_bot * p := le_mul_of_one_le_right h_loc_11796 hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg first_period_eq prime_measure_eq_3)
    nlinarith
  nlinarith

end com_125.Cone.PrimeIntegrals_2
