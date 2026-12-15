module
public import P.ProjectiveResidueFormBound_M04298
public import P.ObservableWeightNonneg_M94598
public import P.SumFiltrationIncrementsCongr_M91076
public import P.UniformizationOfBasisImages_M73033
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem weight_le_of_valuation_le (hW : pri_102) {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : recursive_weight_bound U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem prime_projection_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {j : ℕ}
    (hj : j ≤ n) : nonnegative_function_family_bound n (pri_103 j (recursive_weight_bound U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold pri_103; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact weight_le_of_valuation_le hW hUI μ
    · exact zero_le
  · unfold pri_103; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold pri_103; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem interlaced_upper_weight_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (ha : nonnegative_function_family_bound n a) (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    nonnegative_function_family_bound n (fun i μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) := by
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [pri_103]
    by_cases hμ : μ ∈ U
    · have hg : recursive_weight_bound U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have has_fderiv_at_im_of_has_deriv_at : i = m := by omega
          subst has_fderiv_at_im_of_has_deriv_at
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (h_le_2048 μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : recursive_weight_bound U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem interlaced_lower_weight_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hc : nonnegative_function_family_bound n c) (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    nonnegative_function_family_bound n (fun i μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ) := by
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [pri_103]
    by_cases hμ : μ ∈ U
    · have hg : recursive_weight_bound U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have has_fderiv_at_im_of_has_deriv_at : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [has_fderiv_at_im_of_has_deriv_at] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (h_le_2048 μ hμ))
          rw [has_fderiv_at_im_of_has_deriv_at]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : recursive_weight_bound U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem recursive_weight_smul_fixed {U : Set ℝ} (hUI : U ⊆ ima_100 p) (t : ℝ≥0) : com_125.mat_100 p (t • recursive_weight_bound U) = t • recursive_weight_bound U := by
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp [com_125.mat_100, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [com_125.mat_100, Set.indicator_of_notMem hμ, recursive_weight_bound, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem recursive_weight_self_pairing {U : Set ℝ} (hUI : U ⊆ ima_100 p) (t t' : ℝ≥0) :
    summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (t • recursive_weight_bound U)) (com_125.mat_100 p (t' • recursive_weight_bound U)) = ((t : ℝ) - t') ^ 2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  rw [recursive_weight_smul_fixed hUI, recursive_weight_smul_fixed hUI]
  unfold summable_on_cone_of_polynomial_bound pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem interval_weight_comparison {U : Set ℝ} (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    subspace_comparison p n (interval_weight_sequence U m ε) (pri_103 (m + 1) (recursive_weight_bound U)) = (ε : ℝ) ^ 2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  unfold subspace_comparison
  rw [Finset.sum_eq_single m]
  · have h1 : interval_weight_sequence U m ε m = (1 - ε) • recursive_weight_bound U := by simp [interval_weight_sequence]
    have h2 : pri_103 (m + 1) (recursive_weight_bound U) m = (1 : ℝ≥0) •  recursive_weight_bound U := by simp [pri_103]
    rw [h1, h2, recursive_weight_self_pairing hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : interval_weight_sequence U m ε i = pri_103 (m + 1) (recursive_weight_bound U) i := by
      simp only [interval_weight_sequence, pri_103]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold summable_on_cone_of_polynomial_bound
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem scale_weight_comparison {U : Set ℝ} (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    subspace_comparison p n (scale_weight_1 U m ε) (pri_103 m (recursive_weight_bound U)) = (ε : ℝ) ^ 2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  unfold subspace_comparison
  rw [Finset.sum_eq_single m]
  · have h1 : scale_weight_1 U m ε m = ε • recursive_weight_bound U := by simp [scale_weight_1]
    have h2 : pri_103 m (recursive_weight_bound U) m = (0 : ℝ≥0) •  recursive_weight_bound U := by simp [pri_103]
    rw [h1, h2, recursive_weight_self_pairing hUI]
    push_cast
    ring
  · intro i _ hi
    have h : scale_weight_1 U m ε i = pri_103 m (recursive_weight_bound U) i := by
      simp only [scale_weight_1, pri_103]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold summable_on_cone_of_polynomial_bound
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem interval_weight_sequence_bound_1 (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : nonnegative_function_family_bound n (interval_weight_sequence U m ε) := by
  have hg : Measurable (recursive_weight_bound U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * recursive_weight_bound U μ ≤ recursive_weight_bound U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold interval_weight_sequence; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold interval_weight_sequence; split_ifs
    · exact weight_le_of_valuation_le hW hUI μ
    · exact (hle μ).trans (weight_le_of_valuation_le hW hUI μ)
    · exact zero_le
  · unfold interval_weight_sequence
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold interval_weight_sequence; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem scale_weight_family_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : nonnegative_function_family_bound n (scale_weight_1 U m ε) := by
  have hg : Measurable (recursive_weight_bound U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * recursive_weight_bound U μ ≤ recursive_weight_bound U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold scale_weight_1; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold scale_weight_1; split_ifs
    · exact weight_le_of_valuation_le hW hUI μ
    · exact (hle μ).trans (weight_le_of_valuation_le hW hUI μ)
    · exact zero_le
  · unfold scale_weight_1
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold scale_weight_1; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem fundamental_interval_limit (hW : pri_102) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    measurable_bounded_on_fundamental_interval p (com_125.mat_100 p f) := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator h_loc_18809, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [com_125.mat_100, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem profile_pairing_smul_right_1 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : pri_101 p f (t • g) = t * pri_101 p f g := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem prime_profile_pairing_zero_1 (f : ℝ → ℝ≥0) : pri_101 p f 0 = 0 := by
  unfold pri_101; simp

omit [W.IsDense] in
theorem local_mean_square_zero : com_125.mat_100 p 0 = 0 := by
  funext μ; simp [com_125.mat_100]

omit [W.IsDense] in
theorem prime_profile_pairing_comm_1 (f g : ℝ → ℝ≥0) : pri_101 p f g = pri_101 p g f := by
  unfold pri_101; congr 1; funext μ; ring

omit [W.IsDense] in
theorem interlaced_profile_estimate_2 (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    pri_101 p (com_125.mat_100 p ((fun μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) + fun μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ))
            (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) +
      pri_101 p (com_125.mat_100 p ((fun μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) ⊓ fun μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ))
        (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i - pri_103 m (recursive_weight_bound U) i)) =
      pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) + pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i)) -
        (if i < m then 2 * θ * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) else 0) := by
  classical
  have hcg : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by simpa using recursive_weight_smul_fixed hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → recursive_weight_bound U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → recursive_weight_bound U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have h_loc_6140 : measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact weight_le_of_valuation_le hW hUI μ⟩⟩
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : pri_103 m (recursive_weight_bound U) i = recursive_weight_bound U := by simp [pri_103, h]
    have hb : pri_103 (m + 1) (recursive_weight_bound U) i = recursive_weight_bound U := by simp [pri_103, show i < m + 1 by omega]
    rw [he, hb, tsub_self, local_mean_square_zero, prime_profile_pairing_zero_1,             add_zero, if_pos h, hcg]
    rw [prime_profile_pairing_comm_1 _ (recursive_weight_bound U), prime_profile_pairing_comm_1 _ (recursive_weight_bound U),    prime_profile_pairing_comm_1 _ (recursive_weight_bound U)]
    have hsum : com_125.mat_100 p (a i) + com_125.mat_100 p (c i) =
        com_125.mat_100 p ((fun μ => a i μ - θ * recursive_weight_bound U μ) + fun μ => c i μ - θ * recursive_weight_bound U μ) + (2 * θ) • recursive_weight_bound U := by
      funext μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, com_125.mat_100, Set.indicator_of_mem hμ]
        have h1 : θ * recursive_weight_bound U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (h_le_2048 μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * recursive_weight_bound U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (h_le_2048 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [com_125.mat_100, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := fundamental_interval_limit hW (ha.1 i) (h_le_6021 i)
    have hcc : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (c i)) := fundamental_interval_limit hW (hc.1 i) (hBc i)
    have hX : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p ((fun μ => a i μ - θ * recursive_weight_bound U μ) + fun μ => c i μ - θ * recursive_weight_bound U μ)) :=
      fundamental_interval_limit hW (((ha.1 i).sub (measurable_const.mul    h_loc_6140.1)).add ((hc.1 i).sub (measurable_const.mul h_loc_6140.1)))
        (B := Dua_101 + Int_101) fun μ => add_le_add (tsub_le_self.trans (h_le_6021 i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := prime_profile_pairing_add_right_1 hca hcc h_loc_6140
    rw [hsum, prime_profile_pairing_add_right_1 hX (h_loc_6140.smul _) h_loc_6140, profile_pairing_smul_right_1] at e1
    push_cast at e1
    linarith
  · subst h
    have he : pri_103 i (recursive_weight_bound U) i = 0 := by simp [pri_103]
    have hb : pri_103 (i + 1) (recursive_weight_bound U) i = recursive_weight_bound U := by simp [pri_103]
    rw [he, hb, tsub_zero, local_mean_square_zero, prime_profile_pairing_zero_1, prime_profile_pairing_zero_1, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, com_125.mat_100, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (h_le_2048 μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  · have he : pri_103 m (recursive_weight_bound U) i = 0 := by simp [pri_103, show ¬ i < m by omega]
    have hb : pri_103 (m + 1) (recursive_weight_bound U) i = 0 := by simp [pri_103, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [local_mean_square_zero, prime_profile_pairing_zero_1]

end com_125.Cone.PrimeMeasures_2
