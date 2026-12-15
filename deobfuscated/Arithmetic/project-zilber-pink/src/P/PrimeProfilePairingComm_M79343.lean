module
public import P.RecursiveWeightEstimate_M04439
public import P.AggregateProfileBound_M90746
public import P.ExistsRescaledParameterBounds_M77223
public import P.MatrixBoundsOfEntrywiseApprox_M14974

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeWeights_5
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem truncated_recursive_weight_apply (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • pri_103 j (recursive_weight_bound U)) i μ = if i < j then t * recursive_weight_bound U μ else 0 := by
  unfold pri_103
  by_cases h : i < j <;> simp [h]

theorem measurable_smul_prime_projection {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • pri_103 j (recursive_weight_bound U)) i) := by
  have hg : Measurable (recursive_weight_bound U) := measurable_real_toNNReal.indicator hU
  unfold pri_103
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem nonnegative_family_bound_sub {a f : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hf : ∀ i, Measurable (f i))
    (h_mem_1416 : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : nonnegative_function_family_bound n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, h_mem_1416, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem interlaced_weight_estimate {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    nonnegative_function_family_bound n (a - min ω 1 • pri_103 (m + 1) (recursive_weight_bound U)) ∧ nonnegative_function_family_bound n (c - min ω 1 • pri_103 m (recursive_weight_bound U)) ∧
      (∀ i, ∀ μ ∈ ima_100 p, (c - min ω 1 • pri_103 m (recursive_weight_bound U)) i μ ≤ (a - min ω 1 • pri_103 (m + 1) (recursive_weight_bound U)) i μ) ∧
      min ω 1 • pri_103 (m + 1) (recursive_weight_bound U) + (a - min ω 1 • pri_103 (m + 1) (recursive_weight_bound U)) = a ∧
      min ω 1 • pri_103 m (recursive_weight_bound U) + (c - min ω 1 • pri_103 m (recursive_weight_bound U)) = c := by
  set θ := min ω 1 with hθ
  have h_le_5186 : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have length_condition : ∀ μ, μ ∉ U → recursive_weight_bound U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * recursive_weight_bound U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * recursive_weight_bound U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, recursive_weight_bound, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right h_le_5186 zero_le
    calc c m μ + θ * recursive_weight_bound U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have h_loc_1157 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * recursive_weight_bound U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have h_cont_15 : ∀ i, ∀ μ ∈ U, i < m → θ * recursive_weight_bound U μ ≤ c i μ := fun i μ hμ hi =>
    (h_loc_1157 (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nonnegative_family_bound_sub ha (fun i => measurable_smul_prime_projection hU _ _ i)
      (fun i μ => ?_)
    rw [truncated_recursive_weight_apply, truncated_recursive_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [length_condition μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine nonnegative_family_bound_sub hc (fun i => measurable_smul_prime_projection hU _ _ i)
      (fun i μ => ?_)
    rw [truncated_recursive_weight_apply, truncated_recursive_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [length_condition μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ h_loc_18809
    simp only [Pi.sub_apply]
    rw [truncated_recursive_weight_apply, truncated_recursive_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ h_loc_18809).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ h_loc_18809).1
    · rw [length_condition μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ h_loc_18809).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [truncated_recursive_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_loc_1157 i μ hμ (by omega)
      · rw [length_condition μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [truncated_recursive_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_cont_15 i μ hμ hi
      · rw [length_condition μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem measurable_set_prime_domain : MeasurableSet (ima_100 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1

theorem prime_profile_pairing_comm_1 (f g : ℝ → ℝ≥0) : pri_101 p f g = pri_101 p g f := by
  unfold pri_101
  congr 1
  funext μ
  ring

theorem profile_pairing_smul_right (f g : ℝ → ℝ≥0) (t : ℝ≥0) : pri_101 p f (t • g) = t * pri_101 p f g := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem profile_measurable_bounded_on_interval {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    measurable_bounded_on_fundamental_interval p (com_125.mat_100 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator measurable_set_prime_domain, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ ima_100 p
  · simp [com_125.mat_100, Set.indicator_of_mem hμ, hB μ]
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

theorem bounded_measurable_recursive_weight {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) : measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) := by
  obtain ⟨hm, hb⟩ := PrimeMeasure_13.recursive_weight_measurable_and_le hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem bounded_measurable_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_on_fundamental_interval p (f i)) :
    measurable_bounded_on_fundamental_interval p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact measurable_bounded_on_fundamental_interval.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem prime_pairing_sum_right {ι : Type} {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, measurable_bounded_on_fundamental_interval p (f i)) : pri_101 p δ (∑ i ∈ s, f i) = ∑ i ∈ s, pri_101 p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pri_101]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, prime_profile_pairing_add_right_1 (hf j) (bounded_measurable_finset_sum s hf) hδ, ih]

theorem scaled_component_bound {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : nonnegative_function_family_bound n (t • pri_103 j (recursive_weight_bound U)) := by
  refine PrimeMeasure_13.family_bound_of_antitone hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold pri_103
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem inner_product_eq_sum {U : Set ℝ} (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • recursive_weight_bound U) :
    sum_100 p n f g = ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (f i)) (recursive_weight_bound U) + x₁ * pri_101 p (com_125.mat_100 p (f m)) (recursive_weight_bound U) := by
  unfold sum_100
  have hP : ∀ i, pri_101 p (com_125.mat_100 p (f i)) (com_125.mat_100 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * pri_101 p (com_125.mat_100 p (f i)) (recursive_weight_bound U) := by
    intro i
    rw [hg i, PrimeMeasure_13.local_profile_smul, PrimeMeasure_13.local_measure_tendsto_zero hUI, profile_pairing_smul_right]
  have hsplit : ∀ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (f i)) (com_125.mat_100 p (g i)) =
      (if i < m then pri_101 p (com_125.mat_100 p (f i)) (recursive_weight_bound U) else 0) +
        (if i = m then x₁ * pri_101 p (com_125.mat_100 p (f i)) (recursive_weight_bound U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem recursive_weight_local_transform {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • recursive_weight_bound U + f') :
    pri_101 p (com_125.mat_100 p f) (recursive_weight_bound U) = pri_101 p (com_125.mat_100 p f') (recursive_weight_bound U) + t * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hc : com_125.mat_100 p f = t • recursive_weight_bound U + com_125.mat_100 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp [com_125.mat_100, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [com_125.mat_100, Set.indicator_of_notMem hμ, recursive_weight_bound, hμU]
  have hγ := bounded_measurable_recursive_weight hU hUI
  have hγ' : measurable_bounded_on_fundamental_interval p (t • recursive_weight_bound U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, prime_profile_pairing_comm_1, prime_profile_pairing_add_right_1 hγ' (profile_measurable_bounded_on_interval hf' hb) hγ, profile_pairing_smul_right, prime_profile_pairing_comm_1 (recursive_weight_bound U) (com_125.mat_100 p f')]
  ring

theorem uniform_filtration_sum_bounded {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    bou_100 E (sum_filtration_increments S n a E) := by
  have h := (filtration_sum_descends S ha le_rfl hE).1
  have hr : dist_le_of_rare_residue_error p n ∘ E = E := by
    funext ω
    simp [dist_le_of_rare_residue_error]
  rwa [hr] at h

theorem projective_residue_trace_estimate {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (v : OnePoint (ZMod p)) : mem_polar_cone_1 (projective_residue_weight S n a c E₁ E₂ v) ∧ bou_100 (exi_114 E₁ E₂) (projective_residue_weight S n a c E₁ E₂ v) := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  refine ⟨PrimeWeights.sum_mem_polar_cone_1 (equivariant_sum_filtration_increments S ha) (equivariant_sum_filtration_increments S hc) hl,
    ModularMeasures.exists_uniform_witt_bound_1 ((uniform_filtration_sum_bounded S ha hl.exists_level_three_translate).mono ?_) ((uniform_filtration_sum_bounded S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projective_linear_combination, h.2]
    | coe s => simp [projective_linear_combination, h.1, h.2]
  · intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projective_cases, h.1]
    | coe s => simp [projective_cases, h.2]

theorem projective_residue_weight_smul {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (t : ℝ≥0)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n (t • a) (t • c) E₁ E₂ v = t • projective_residue_weight S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := uniformization_projective_transform (p := p) hE v
  unfold projective_residue_weight scaled_pair_sum
  rw [sum_filtration_increments_smul S ha t hL.exists_level_three_translate, sum_filtration_increments_smul S hc t hL.snd, MetricCone.smul_metric_cone_box]

end com_125.PrimeWeights_5
