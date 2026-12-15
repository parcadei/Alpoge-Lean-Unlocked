module
public import P.BoundedParameterSetFamily_M14013
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

theorem one_lt_and_lt_prime_of_mem (hW : pri_102) {μ : ℝ} (h : μ ∈ ima_100 p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem recursive_weight_bound_le_prime (hW : pri_102) {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
  unfold recursive_weight_bound
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (one_lt_and_lt_prime_of_mem hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(one_lt_and_lt_prime_of_mem hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurable_recursive_weight_bound_1 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (recursive_weight_bound U) :=
  measurable_real_toNNReal.indicator hU

private theorem prime_component_projection_bounded {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    nonnegative_function_family_bound n (pri_103 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold pri_103; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold pri_103; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold pri_103; funext μ; simp [show ¬ m < j by omega]

theorem interval_weights_bounded (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : nonnegative_function_family_bound n (interval_weight_sequence U m ε) ∧ nonnegative_function_family_bound n (scale_weight_1 U m ε) := by
  have hg := measurable_recursive_weight_bound_1 hU
  have hb := recursive_weight_bound_le_prime hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold interval_weight_sequence; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold interval_weight_sequence; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold interval_weight_sequence; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold interval_weight_sequence; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold scale_weight_1; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold scale_weight_1; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold scale_weight_1; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold scale_weight_1; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem tendsto_zero_of_supported {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ ima_100 p, γ μ = 0) : com_125.mat_100 p γ = γ := by
  funext μ
  unfold com_125.mat_100
  by_cases hμ : μ ∈ ima_100 p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem finite_union_weight_zero {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : recursive_weight_bound U μ = 0 := by
  unfold recursive_weight_bound
  exact Set.indicator_of_notMem h _

theorem prime_profile_pairing_smul_self (γ : ℝ → ℝ≥0) (c : ℝ≥0) : pri_101 p (c • γ) (c • γ) = (c : ℝ) ^ 2 * pri_101 p γ γ := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem prime_profile_pairing_zero_2 : pri_101 p 0 0 = 0 := by
  unfold pri_101
  simp

theorem sum_range_step {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem complement_interval_pairing (hUI : U ⊆ ima_100 p) (i : ℕ) :
    pri_101 p (com_125.mat_100 p (interval_weight_sequence U m ε i)) (com_125.mat_100 p (interval_weight_sequence U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have wed_100 : ∀ μ ∉ ima_100 p, interval_weight_sequence U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold interval_weight_sequence; split_ifs <;> simp [finite_union_weight_zero this]
  rw [tendsto_zero_of_supported wed_100]
  unfold interval_weight_sequence
  split_ifs
  · ring
  · rw [prime_profile_pairing_smul_self]
  · rw [prime_profile_pairing_zero_2]; ring

theorem interval_pairing (hUI : U ⊆ ima_100 p) (i : ℕ) :
    pri_101 p (com_125.mat_100 p (scale_weight_1 U m ε i)) (com_125.mat_100 p (scale_weight_1 U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have wed_100 : ∀ μ ∉ ima_100 p, scale_weight_1 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold scale_weight_1; split_ifs <;> simp [finite_union_weight_zero this]
  rw [tendsto_zero_of_supported wed_100]
  unfold scale_weight_1
  split_ifs
  · ring
  · rw [prime_profile_pairing_smul_self]
  · rw [prime_profile_pairing_zero_2]; ring

theorem scale_weight_le_interval_weight (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : scale_weight_1 U m ε i μ ≤ interval_weight_sequence U m ε i μ := by
  unfold scale_weight_1 interval_weight_sequence
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem projective_residue_weight_interval (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    isi_100 (k • projective_residue_weight S n (interval_weight_sequence U m ε) (scale_weight_1 U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
  have congruent_one_pow : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := interval_weights_bounded hW hU hUI hm ε congruent_one_pow
  have hle : ∀ i, ∀ μ ∈ ima_100 p, scale_weight_1 U m ε i μ ≤ interval_weight_sequence U m ε i μ := fun i μ _ => scale_weight_le_interval_weight hε i μ
  rw [gauss_valuation_smul, mul_pow, ← pairing_self_eq_norm_sq, modular_estimate_of_domination S hb hb he he hle hle hE s]
  unfold sum_100
  simp_rw [complement_interval_pairing hUI, interval_pairing hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_range_step hm, sum_range_step hm]
  ring

theorem projective_weight_sum_zero_1 (N : Finset (OnePoint (ZMod p))) : projective_weight_sum_2 N (fun _ => 0) = 0 :=
  le_antisymm ((projective_weight_sum_le_sum_1 N _).trans (by simp)) zero_le

theorem residue_square_comparison (hW : pri_102) (hUI : U ⊆ ima_100 p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (1 / 2) * (∑ _v ∈ N, ((pri_103 (m + 1) (recursive_weight_bound U) i μ : ℝ) + (pri_103 m (recursive_weight_bound U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (fin_112 N ((fun _ => pri_103 (m + 1) (recursive_weight_bound U)) - fun _ => pri_103 m (recursive_weight_bound U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (recursive_weight_bound U μ : ℝ) ^ 2 := by
  have hμ1 := (one_lt_and_lt_prime_of_mem hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold fin_112 pri_103
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : recursive_weight_bound U μ = μ.toNNReal := by unfold recursive_weight_bound; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, projective_weight_sum_zero_1, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (projective_weight_estimate (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [projective_set_weight] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [projective_weight_sum_zero_1]
  · have hg : recursive_weight_bound U μ = 0 := finite_union_weight_zero hU
    split_ifs <;> simp [hg, projective_weight_sum_zero_1]

private theorem measurable_fundamental_interval (hW : pri_102) : MeasurableSet (ima_100 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem projective_residue_weight_successor (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hb : nonnegative_function_family_bound n (pri_103 (m + 1) (recursive_weight_bound U)) := prime_component_projection_bounded hm (measurable_recursive_weight_bound_1 hU) (recursive_weight_bound_le_prime hW hUI)
  have he : nonnegative_function_family_bound n (pri_103 m (recursive_weight_bound U)) := prime_component_projection_bounded hm.le (measurable_recursive_weight_bound_1 hU) (recursive_weight_bound_le_prime hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ := by
    intro _ i μ _
    unfold pri_103
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := independent_projective_weight_estimate S (N := N) (a := fun _ => pri_103 (m + 1) (recursive_weight_bound U)) (c := fun _ => pri_103 m (recursive_weight_bound U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : characteristic_locus => ()) (ResidueSums.indep_const_of_loc hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => pri_109 g) s
  have h_loc_18809 := measurable_fundamental_interval (p := p) hW
  have hint : ∀ i, ∫ μ in ima_100 p, ((1 / 2) * (∑ _v ∈ N, ((pri_103 (m + 1) (recursive_weight_bound U) i μ : ℝ) + (pri_103 m (recursive_weight_bound U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (fin_112 N ((fun _ => pri_103 (m + 1) (recursive_weight_bound U)) - fun _ => pri_103 m (recursive_weight_bound U)) i μ : ℝ) ^ 2) ∂rea_101 p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    intro i
    rw [setIntegral_congr_fun h_loc_18809 fun μ hμ => residue_square_comparison hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold pri_101
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [finite_union_weight_zero fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) s) ^ 2
      = isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [box_zero_eq_top]
    _ ≤ _ := key
    _ = _ := by
      simp only [ContinuousMeasureTheory_1.finite_point_modification_zero_1]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, sum_range_step hm]
      unfold isi_100
      simp

end com_125.Cone
