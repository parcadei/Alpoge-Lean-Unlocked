module

public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open MeasureTheory Set Real

private theorem volume_abs_shell_le (r δ : ℝ) (hδ : 0 ≤ δ) :
    volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ⊆ Icc (-(r + δ)) (-r) ∪ Icc r (r + δ) := by
    rintro b ⟨h₁, h₂⟩
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h₁ h₂
      exact Or.inr ⟨h₁, h₂⟩
    · rw [abs_of_neg hb] at h₁ h₂
      exact Or.inl ⟨by linarith, by linarith⟩
  calc volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ}
      ≤ volume (Icc (-(r + δ)) (-r) ∪ Icc r (r + δ)) := measure_mono hsub
    _ ≤ volume (Icc (-(r + δ)) (-r)) + volume (Icc r (r + δ)) := measure_union_le _ _
    _ = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf

private theorem volume_discriminant_slice_le {a X : ℝ} (hX : 0 < X) (ha : a < 0) (h_loc_2332 : X ≤ |a| ^ 3) :
    volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ≤
      ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by
  have habs : 0 < |a| := abs_pos.mpr ha.ne
  set s := |a| ^ ((3 : ℝ) / 2) with h_arg_4937
  have hs : 0 < s := rpow_pos_of_pos habs _
  have det_eq_weight_two_minor : s ^ 2 = |a| ^ 3 := by
    rw [h_arg_4937, ← rpow_natCast, ← rpow_mul habs.le]; norm_num
  have h_loc_14487 : a ^ 3 = -|a| ^ 3 := by rw [abs_of_neg ha]; ring
  set δ := X / 9 * |a| ^ (-(3 : ℝ) / 2) with h_arg_4088
  have h_mem_15 : δ * s = X / 9 := by
    rw [h_arg_4088, h_arg_4937, mul_assoc, ← rpow_add habs]; norm_num
  have hδ : 0 ≤ δ := by positivity
  set c := (4 * |a| ^ 3 - X) / 27 with h_arg_3144
  have hc : 0 ≤ c := by rw [h_arg_3144]; linarith
  set r := √c with h_arg_1849
  have rea_104 : r ^ 2 = c := sq_sqrt hc
  have hrs : s / 3 ≤ r := by
    rw [h_arg_1849, ← sqrt_sq (by positivity : 0 ≤ s / 3)]
    exact sqrt_le_sqrt (by rw [h_arg_3144, div_pow, det_eq_weight_two_minor]; linarith)
  have hsub : {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ⊆ {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := by
    intro b hb
    rw [mem_ofPred_eq, h_loc_14487, abs_le] at hb
    refine ⟨?_, ?_⟩
    · rw [h_arg_1849, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by rw [h_arg_3144]; linarith)
    · rw [← sq_le_sq₀ (abs_nonneg b) (by positivity), sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hrs hδ, sq_nonneg δ]
  calc volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X}
      ≤ volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * δ) := volume_abs_shell_le r δ hδ
    _ = ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by rw [h_arg_4088]; ring_nf

private theorem lintegral_neg_rpow_tail {X z : ℝ} (hX : 0 ≤ X) (hz : 0 < z) :
    ∫⁻ a in Iic (-z), ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) =
      ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(3 : ℝ) / 2 < -1 := by norm_num
  have h_integrable_46 : IntegrableOn (fun x : ℝ ↦ 2 * X / 9 * |x| ^ (-(3 : ℝ) / 2)) (Ioi z) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt parabolic_lie_automorphism_exp_of_nilpotent_ad hz).const_mul (2 * X / 9))
      (fun x hx ↦ by rw [abs_of_pos (hz.trans hx)]) measurableSet_Ioi
  have h_integrable : IntegrableOn (fun a : ℝ ↦ 2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) (Iic (-z)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding fun x : ℝ ↦ -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simpa [Function.comp_def, neg_preimage, neg_Iic] using
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h_integrable_46
  rw [← ofReal_integral_eq_lintegral_ofReal h_integrable
    (Filter.Eventually.of_forall fun a ↦ ?_), ← integral_comp_neg_Ioi]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ 2 * X / 9 * x ^ (-(3 : ℝ) / 2))
      (fun x hx ↦ by rw [abs_neg, abs_of_pos (hz.trans hx)]), integral_const_mul,
      integral_Ioi_rpow_of_lt parabolic_lie_automorphism_exp_of_nilpotent_ad hz]
    norm_num
    ring
  · simp only [Pi.zero_apply]
    positivity

theorem extended_measure_condition_holds : planar_volume_tail_bound := by
  intro σ hσ X Z hX hXZ
  have int_109 : 0 < Z := hX.trans_le hXZ
  set z := Z ^ ((1 : ℝ) / 3) with h_arg_4264
  have hz : 0 < z := rpow_pos_of_pos int_109 _
  have hz3 : z ^ 3 = Z := by
    rw [h_arg_4264, ← rpow_natCast, ← rpow_mul int_109.le]; norm_num
  set T := {p : ℝ × ℝ | p.1 ≤ -z ∧ |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X} with h_arg_13751
  have hTm : MeasurableSet T := by
    change MeasurableSet ({p : ℝ × ℝ | p.1 ≤ -z} ∩ {p | |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X})
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsub : {p : ℝ × ℝ | p ∈ signed_region_1 σ X ∧ Z < |p.1| ^ 3} ⊆ T := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, h₃⟩
    have hD : |4 * a ^ 3 + 27 * b ^ 2| ≤ X := by
      rcases hσ with rfl | rfl
      · push_cast at h₁ h₂
        rw [abs_of_pos (by linarith)]; linarith
      · push_cast at h₁ h₂
        rw [abs_of_neg (by linarith)]; linarith
    have ha : a < 0 := by
      by_contra! ha
      rw [abs_of_nonneg ha] at h₃
      rw [abs_le] at hD
      nlinarith [sq_nonneg b]
    have hza : z < |a| := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg a) (hz3 ▸ h₃)
    exact ⟨by rw [abs_of_neg ha] at hza; linarith, hD⟩
  have height_bihomogeneous_le : ∀ a : ℝ, volume (Prod.mk a ⁻¹' T) ≤
      (Iic (-z)).indicator (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := by
    intro a
    by_cases ha : a ≤ -z
    · rw [indicator_of_mem (show a ∈ Iic (-z) from ha)]
      have h_loc_2332 : X ≤ |a| ^ 3 := by
        rw [abs_of_neg (by linarith)]
        nlinarith [pow_le_pow_left₀ hz.le (show z ≤ -a by linarith) 3]
      refine le_trans (measure_mono fun b hb ↦ hb.2) (volume_discriminant_slice_le hX (by linarith) h_loc_2332)
    · rw [indicator_of_notMem (show a ∉ Iic (-z) from ha)]
      simp [h_arg_13751, ha]
  calc volume {p : ℝ × ℝ | p ∈ signed_region_1 σ X ∧ Z < |p.1| ^ 3}
      ≤ volume T := measure_mono hsub
    _ = ∫⁻ a, volume (Prod.mk a ⁻¹' T) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    _ ≤ ∫⁻ a, (Iic (-z)).indicator
          (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := lintegral_mono height_bihomogeneous_le
    _ = ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
      rw [lintegral_indicator measurableSet_Iic, lintegral_neg_rpow_tail hX.le hz]
    _ ≤ ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6)) := by
      have h_loc_568 : z ^ (-(1 : ℝ) / 2) = Z ^ (-(1 : ℝ) / 6) := by
        rw [h_arg_4264, ← rpow_mul int_109.le]; norm_num
      rw [h_loc_568]
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [rpow_nonneg int_109.le (-(1 : ℝ) / 6)])

end Corollaries_1.PrimeWeights_3
