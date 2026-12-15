module
public import P.WeightLeOfValuationLe_M06871

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2.PrimeDensity_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100
open com_125.Cone.PrimeMeasures_2

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def rescale_measure_family (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - pri_103 n (fun _ : ℝ => r) i μ

theorem nonnegative_prime_projection_const (n : ℕ) (r : ℝ≥0) : nonnegative_function_family_bound n (pri_103 n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold pri_103; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold pri_103; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold pri_103; rw [if_neg (by omega)]

theorem prime_component_projection_const {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : pri_103 n (fun _ : ℝ => r) i μ = r := by
  simp only [pri_103, if_pos hi]

theorem nonnegative_rescale_family (ha : nonnegative_function_family_bound n a) (r : ℝ≥0) : nonnegative_function_family_bound n (rescale_measure_family n r a) := by
  have hβ := nonnegative_prime_projection_const n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold rescale_measure_family
    by_cases h : i + 1 < n
    · rw [prime_component_projection_const h, prime_component_projection_const (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [rescale_measure_family, ha.2.2.2 i hi]

theorem prime_component_rescale_decomposition (ha : nonnegative_function_family_bound n a) {r : ℝ≥0} (hra : ∀ μ ∈ ima_100 p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ ima_100 p, a i μ = (pri_103 n (fun _ : ℝ => r) + rescale_measure_family n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = pri_103 n (fun _ : ℝ => r) i μ + (a i μ - pri_103 n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [prime_component_projection_const h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [pri_103, if_neg h, Pi.zero_apply]
    exact zero_le

theorem recursive_weight_measurable_bounded (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact weight_le_of_valuation_le hW hUI μ⟩⟩

theorem local_profile_add (hW : pri_102) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    pri_101 p (com_125.mat_100 p (f + g)) γ = pri_101 p (com_125.mat_100 p f) γ + pri_101 p (com_125.mat_100 p g) γ := by
  have h : com_125.mat_100 p (f + g) = com_125.mat_100 p f + com_125.mat_100 p g := by
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp [com_125.mat_100, Set.indicator_of_mem hμ]
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  rw [h, prime_profile_pairing_comm_1 (com_125.mat_100 p f + com_125.mat_100 p g) γ, prime_profile_pairing_add_right_1 (fundamental_interval_limit hW hf hfB) (fundamental_interval_limit hW hg hgB) hγ,
    prime_profile_pairing_comm_1 γ (com_125.mat_100 p f), prime_profile_pairing_comm_1 γ (com_125.mat_100 p g)]

theorem prime_component_profile_expansion (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (ha : nonnegative_function_family_bound n a)
    (hc : nonnegative_function_family_bound n c) (m i : ℕ) :
    pri_101 p (com_125.mat_100 p ((a + c) i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) +
            (if i = m then pri_101 p (com_125.mat_100 p (c i)) (recursive_weight_bound U) else 0) =
      pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) +
        pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i)) := by
  have hγ := recursive_weight_measurable_bounded hW hU hUI
  have hcg : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by simpa using recursive_weight_smul_fixed hUI (1 : ℝ≥0)
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show pri_103 m (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103, h],
      show pri_103 (m + 1) (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact local_profile_add hW (ha.1 i) (hc.1 i) (h_le_6021 i) (hBc i) hγ
  · subst h
    rw [show pri_103 i (recursive_weight_bound U) i = 0 by simp [pri_103], show pri_103 (i + 1) (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103],
      if_pos rfl, hcg, local_mean_square_zero]
    simp only [prime_profile_pairing_zero_1, zero_add]
  · rw [show pri_103 m (recursive_weight_bound U) i = 0 by simp [pri_103, show ¬ i < m by omega],
      show pri_103 (m + 1) (recursive_weight_bound U) i = 0 by simp [pri_103, show ¬ i < m + 1 by omega], if_neg h.ne', local_mean_square_zero]
    simp only [prime_profile_pairing_zero_1, add_zero]

theorem prime_pairing_decomposition (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p)
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {m : ℕ} (hm : m < n) :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (c m)) (recursive_weight_bound U) =
      sum_100 p n a (pri_103 m (recursive_weight_bound U)) + sum_100 p n c (pri_103 (m + 1) (recursive_weight_bound U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => prime_component_profile_expansion hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold sum_100
  exact h

theorem profile_gap_estimate_1 (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (ha : nonnegative_function_family_bound n a)
    (hc : nonnegative_function_family_bound n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ ima_100 p, r ≤ a (n - 1) μ)
    (h_loc_16502 : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    pri_101 p (com_125.mat_100 p ((a + c) i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) +
            (if i = m then pri_101 p (com_125.mat_100 p (c i)) (recursive_weight_bound U) else 0) =
      (if i < m then pri_101 p (com_125.mat_100 p (fun _ : ℝ => r)) (recursive_weight_bound U) else 0) +
        (pri_101 p (com_125.mat_100 p ((rescale_measure_family n r a + c) i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) +
          pri_101 p (com_125.mat_100 p (rescale_measure_family n r a i ⊓ c i))
            (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i - pri_103 m (recursive_weight_bound U) i))) := by
  have hγ := recursive_weight_measurable_bounded hW hU hUI
  have hcg : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by simpa using recursive_weight_smul_fixed hUI (1 : ℝ≥0)
  have ha' := nonnegative_rescale_family ha r
  obtain ⟨Dua_101, h_le_6021⟩ := ha'.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have combine_arithmetic_bounds : i < n := by omega
    rw [show pri_103 m (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103, h],
      show pri_103 (m + 1) (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103, show i < m + 1 by omega], tsub_self, local_mean_square_zero,
      if_neg h.ne, if_pos h]
    simp only [prime_profile_pairing_zero_1,         hcg, add_zero]
    have hsum : com_125.mat_100 p ((a + c) i) = com_125.mat_100 p ((fun _ : ℝ => r) + (rescale_measure_family n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [prime_component_rescale_decomposition             ha hra i μ hμ]
        simp only [Pi.add_apply, prime_component_projection_const combine_arithmetic_bounds, add_assoc]
      · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact local_profile_add hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := Dua_101 + Int_101)
      (fun μ => add_le_add (h_le_6021 i μ) (hBc i μ)) hγ
  · subst h
    rw [show pri_103 i (recursive_weight_bound U) i = 0 by simp [pri_103], show pri_103 (i + 1) (recursive_weight_bound U) i = recursive_weight_bound U by simp [pri_103],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, local_mean_square_zero]
    simp only [prime_profile_pairing_zero_1, zero_add]
    unfold pri_101
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ rescale_measure_family n r a i μ := by
        unfold rescale_measure_family
        rw [prime_component_projection_const hm]
        exact le_tsub_of_add_le_right (h_loc_16502 μ hμU)
      simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμU]
  · rw [show pri_103 m (recursive_weight_bound U) i = 0 by simp [pri_103, show ¬ i < m by omega],
      show pri_103 (m + 1) (recursive_weight_bound U) i = 0 by simp [pri_103, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, local_mean_square_zero]
    simp only [prime_profile_pairing_zero_1, add_zero]

theorem profile_gap_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p)
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ ima_100 p, r ≤ a (n - 1) μ)
    (h_loc_16502 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (c m)) (recursive_weight_bound U) =
      m * pri_101 p (com_125.mat_100 p (fun _ : ℝ => r)) (recursive_weight_bound U) +
        (sum_100 p n (rescale_measure_family n r a + c) (pri_103 m (recursive_weight_bound U)) +
          ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescale_measure_family n r a i ⊓ c i))
            (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i - pri_103 m (recursive_weight_bound U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => profile_gap_estimate_1 hW hU hUI ha hc hm hra h_loc_16502 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then pri_101 p (com_125.mat_100 p (fun _ : ℝ => r)) (recursive_weight_bound U) else 0) =
      m * pri_101 p (com_125.mat_100 p (fun _ : ℝ => r)) (recursive_weight_bound U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold sum_100
  exact h

end com_125.Cone.PrimeIntegrals_2.PrimeDensity_2
