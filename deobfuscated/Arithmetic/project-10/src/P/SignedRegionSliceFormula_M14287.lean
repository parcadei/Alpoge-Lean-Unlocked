module
public import P.NumberFieldPolynomialBound_M22064

public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 MeasureTheory Set

private noncomputable def measure_scale_3 (X u : ℝ) : ℝ := 2 * (√(u + X / 27) - √u)

private lemma volume_of_interval_sandwich {S : Set ℝ} {r : ℝ} (h₁ : Ioo (-r) r ⊆ S)
    (h₂ : S ⊆ Icc (-r) r) : volume S = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((measure_mono h₂).trans_eq ?_) ((le_of_eq ?_).trans (measure_mono h₁))
  · rw [Real.volume_Icc]; congr 1; ring
  · rw [Real.volume_Ioo]; congr 1; ring

private lemma volume_square_le (v : ℝ) : volume {b : ℝ | b ^ 2 ≤ v} = ENNReal.ofReal (2 * √v) :=
  volume_of_interval_sandwich (fun _ hb => (Real.sq_lt.mpr hb).le)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt hb))

private lemma volume_square_lt (v : ℝ) : volume {b : ℝ | b ^ 2 < v} = ENNReal.ofReal (2 * √v) :=
  volume_of_interval_sandwich (fun _ hb => Real.sq_lt.mpr hb)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt (le_of_lt hb)))

private lemma volume_sq_preimage_ioc (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_loc_4613 : {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = {b | b ^ 2 ≤ u + c} \ {b | b ^ 2 ≤ u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_le.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨lt_of_not_ge h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 ≤ u} ⊆ {b | b ^ 2 ≤ u + c} := fun b (hb : b ^ 2 ≤ u) =>
    show b ^ 2 ≤ u + c by linarith
  rw [h_loc_4613, measure_sdiff hsub
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [volume_square_le]; exact ENNReal.ofReal_ne_top), volume_square_le, volume_square_le, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma volume_sq_preimage_ico (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_loc_4613 : {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = {b | b ^ 2 < u + c} \ {b | b ^ 2 < u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_lt.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨le_of_not_gt h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 < u} ⊆ {b | b ^ 2 < u + c} := fun b (hb : b ^ 2 < u) =>
    show b ^ 2 < u + c by linarith
  rw [h_loc_4613, measure_sdiff hsub
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [volume_square_lt]; exact ENNReal.ofReal_ne_top), volume_square_lt, volume_square_lt, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma measure_scale_nonneg {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ measure_scale_3 X u := by
  have := Real.sqrt_le_sqrt (show u ≤ u + X / 27 by linarith)
  unfold measure_scale_3
  linarith

private lemma measure_scale_le_twice_sqrt {X : ℝ} (hX : 0 ≤ X) (u : ℝ) :
    measure_scale_3 X u ≤ 2 * √(X / 27) := by
  unfold measure_scale_3
  rcases le_total u 0 with hu | hu
  · have := Real.sqrt_le_sqrt (show u + X / 27 ≤ X / 27 by linarith)
    rw [Real.sqrt_eq_zero'.mpr hu]
    linarith
  · have h₁ := Real.sq_sqrt hu
    have h₂ := Real.sq_sqrt (show 0 ≤ X / 27 by positivity)
    have h₃ := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg (X / 27))
    have h₄ : √(u + X / 27) ≤ √((√u + √(X / 27)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h₄
    linarith

private lemma measure_scale_monotone_nonpos (X : ℝ) : MonotoneOn (measure_scale_3 X) (Iic 0) := by
  intro u (hu : u ≤ 0) v (wed_100 : v ≤ 0) huv
  simp only [measure_scale_3, Real.sqrt_eq_zero'.mpr hu, Real.sqrt_eq_zero'.mpr wed_100]
  gcongr

private lemma measure_scale_antitone_nonneg {X : ℝ} (hX : 0 ≤ X) :
    AntitoneOn (measure_scale_3 X) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (wed_100 : 0 ≤ v) huv
  have hc : 0 ≤ X / 27 := by positivity
  have key : √(v + X / 27) * √u ≤ √(u + X / 27) * √v := by
    rw [← Real.sqrt_mul (show 0 ≤ v + X / 27 by linarith) u,
      ← Real.sqrt_mul (show 0 ≤ u + X / 27 by linarith) v]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left huv hc])
  have hsq : (√(v + X / 27) + √u) ^ 2 ≤ (√(u + X / 27) + √v) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ v + X / 27 by linarith), Real.sq_sqrt hu,
      Real.sq_sqrt (show 0 ≤ u + X / 27 by linarith), Real.sq_sqrt wed_100]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  unfold measure_scale_3
  linarith

private lemma exists_nonpos_slice_parameter {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ prime_measure_weight σ X = fun a => measure_scale_3 X ((s - 4 * a ^ 3) / 27) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ signed_region_1 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [signed_region_1, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [prime_measure_weight, this, volume_sq_preimage_ioc _ _ (by positivity), ← measure_scale_3,
      ENNReal.toReal_ofReal (measure_scale_nonneg hX _)]
  · refine ⟨-X, by linarith, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ signed_region_1 (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [signed_region_1, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [prime_measure_weight, this, volume_sq_preimage_ico _ _ (by positivity), ← measure_scale_3,
      ENNReal.toReal_ofReal (measure_scale_nonneg hX _)]

private lemma cubic_measure_scale_unimodal {X s : ℝ} (hX : 0 ≤ X) (hs : s ≤ 0) :
    ∃ c : ℝ, MonotoneOn (fun a => measure_scale_3 X ((s - 4 * a ^ 3) / 27)) (Iic c) ∧
      AntitoneOn (fun a => measure_scale_3 X ((s - 4 * a ^ 3) / 27)) (Ici c) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 4 * c ^ 3 = s := ⟨-(-s / 4) ^ (((3 : ℕ) : ℝ)⁻¹), by
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring⟩
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  refine ⟨c, fun a (ha : a ≤ c) b (hb : b ≤ c) hab => ?_, fun a (ha : c ≤ a) b _ hab => ?_⟩
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr hb
    exact measure_scale_antitone_nonneg hX (show (0 : ℝ) ≤ (s - 4 * b ^ 3) / 27 by linarith)
      (show (0 : ℝ) ≤ (s - 4 * a ^ 3) / 27 by linarith) (by linarith)
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr ha
    exact measure_scale_monotone_nonpos X (show (s - 4 * b ^ 3) / 27 ≤ 0 by linarith)
      (show (s - 4 * a ^ 3) / 27 ≤ 0 by linarith) (by linarith)

theorem signed_region_slice_formula : prime_density_condition := by
  intro σ hσ V hV
  obtain ⟨s, hs, height_bihomogeneous_le⟩ := exists_nonpos_slice_parameter hσ hV
  have scaled_root_bound : 2 * √(V / 27) ≤ V ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ V / 27 by positivity), Real.sq_sqrt hV,
      Real.sqrt_nonneg (V / 27), Real.sqrt_nonneg V]
  rw [height_bihomogeneous_le]
  exact ⟨fun a => ⟨measure_scale_nonneg hV _, (measure_scale_le_twice_sqrt hV _).trans scaled_root_bound⟩,
    cubic_measure_scale_unimodal hV hs⟩

end Corollaries_1.ConductorCount_1
