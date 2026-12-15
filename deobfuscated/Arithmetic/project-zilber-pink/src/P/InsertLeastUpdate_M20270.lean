module

public import P.SignedIndicatorEqAndAbs_M64343

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {ι : Type*} [DecidableEq ι]

def weighted_sum_condition (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem weighted_sum_condition.lie_word_functional_of_graph_condition {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : weighted_sum_condition g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem weighted_sum_condition.insert_least_update {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : weighted_sum_condition g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    weighted_sum_condition g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.lie_word_functional_of_graph_condition]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem exists_small_log_parameters {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, weighted_sum_condition g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | eva_108
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, stable_subspace_of_commuting_span⟩ := P.exists_min_image f eva_108
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insert_least_update (Finset.notMem_erase a P) fun i hi => stable_subspace_of_commuting_span i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem is_upper_set_erase_min [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (h_loc_19178 : D ⊆ P) {a : ι}
    (stable_subspace_of_commuting_span : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (stable_subspace_of_commuting_span x (h_loc_19178 hx.2)))

theorem supermodular_upper_set_bound [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, weighted_sum_condition g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | eva_108
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, stable_subspace_of_commuting_span⟩ := P.exists_min_image f eva_108
    have hPa := is_upper_set_erase_min hf hP subset_rfl stable_subspace_of_commuting_span
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.insert_least_update (Finset.notMem_erase a P) fun i hi => stable_subspace_of_commuting_span i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D h_loc_19178 hD => ?_⟩
    by_cases h_le_1732 : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem h_le_1732, Finset.union_eq_right.2 h_loc_19178, Finset.inter_erase,
        Finset.inter_eq_left.2 h_loc_19178] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a h_loc_19178)
        (is_upper_set_erase_min hf hD h_loc_19178 stable_subspace_of_commuting_span)
      rw [← Finset.add_sum_erase D _ h_le_1732, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem h_le_1732]
      exact hle D (Finset.subset_erase.2 ⟨h_loc_19178, h_le_1732⟩) hD

variable [Fintype ι]

def finset_functional (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem finset_functional_weighted_sum (m f : ι → ℝ) :
    finset_functional (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * mat_100 (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [finset_functional, mat_100, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integrable_finset_functional_1 (m f : ι → ℝ) : Integrable (finset_functional (fun D => ∑ i ∈ D, m i) f) := by
  rw [finset_functional_weighted_sum]
  exact integrable_finsetSum _ fun i _ => (int_107 (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem integral_finset_functional (m f : ι → ℝ) :
    ∫ a, finset_functional (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [finset_functional_weighted_sum]
  rw [integral_finsetSum _ fun i _ => (int_107 (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_positive_part_sub]

omit [DecidableEq ι] in
theorem weighted_sum_condition.finset_functional_eq_of_weighted_sum {g : Finset ι → ℝ} {f m : ι → ℝ} (h : weighted_sum_condition g f Finset.univ m) :
    finset_functional g f = finset_functional (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [finset_functional, h a, h.lie_word_functional_of_graph_condition]

theorem integrable_finset_functional {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (finset_functional g f) := by
  obtain ⟨m, hm⟩ := exists_small_log_parameters h0 f Finset.univ
  rw [hm.finset_functional_eq_of_weighted_sum]
  exact integrable_finset_functional_1 m f

private theorem finset_function_le_of_upper_sets [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : weighted_sum_condition g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    finset_functional g f a ≤ finset_functional (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [finset_functional, hw.lie_word_functional_of_graph_condition]
  split_ifs <;> linarith

theorem supermodular_monotone_comparison [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, finset_functional g f a) + ∫ a, finset_functional g f' a ≤ ∫ a, finset_functional g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := supermodular_upper_set_bound h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have ist_101 := integral_mono (integrable_finset_functional h0 f) (integrable_finset_functional_1 m f) (finset_function_le_of_upper_sets hf hw hle)
  have ite_101 := integral_mono (integrable_finset_functional h0 f') (integrable_finset_functional_1 m f') (finset_function_le_of_upper_sets hf' hw hle)
  rw [integral_finset_functional] at ist_101 ite_101
  rw [hw.finset_functional_eq_of_weighted_sum, integral_finset_functional]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end Ari_102.Mri_100.FiniteSumIntegration
