module

public import P.RankPreservingEvaluationBound_M62856

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : NormalizedMeasureAction K} [W.IsDense] {L : RankPreservingEvaluation W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ}

private theorem le_mul_of_reciprocal_bound_1 {ϑ P d B : ℝ} (hP : 0 ≤ P) (theta_pos_1 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right theta_pos_1 hd]

private theorem sq_add_add_le {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem finite_measure_parameter_bound {π P τ ϑ R m : ℝ} {N : ℕ} {x definable_exists_of_reindexing z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ h_loc_13854 ξ : Mri_100 L.S}
    (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (theta_pos_1 : 1 ≤ ϑ * P) (h_inj_100 : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : siegel_uniformization_1 E) (hi : Indep E Z)
    (hx : ∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ filtration_level_condition (definable_exists_of_reindexing i) R ∧ dist (definable_exists_of_reindexing i) (x i) ≤ τ) (n₀ : mem_polar_cone_1 x₀) (f₀ : bou_100 E x₀)
    (hz : ∀ i, bou_100 Z (z i) ∧ filtration_level_condition (z i) R ∧ isi_100 (z i) ≤ m) (hχ : filtration_level_condition χ R) (fin : L.filtration_mass χ ≠ ∞)
    (h_arg_14225 : ϑ * (L.filtration_mass χ).toReal ≤ 1) (mab_100 : ∀ i, dist (L.eval_bind_1 (ν i) χ) (x i) ≤ 3) (uniformized_family_estimate : dist (L.eval_bind_1 c₀ χ) x₀ ≤ 3)
    (h₀ : L.weighted_filtration_condition ν ϑ z h_loc_13854) (r₀ : filtration_level_condition h_loc_13854 R) (h_loc_4578 : ∀ c, bou_100 Z (L.eval_bind_1 c h_loc_13854))
    (h : L.weighted_filtration_condition ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ) (r : filtration_level_condition ξ (2 * R)) :
    dist (L.eval_bind_1 c₀ ξ) (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have h_le_7333 : 0 ≤ ϑ := by nlinarith
  have h_loc_6163 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have block_witt_lift : ∀ i, isi_100 (z i) ≤ P := fun i => ((hz i).2.1.exists_uniform_weight_power_bound W.mass).1.trans h_inj_100
  have hR : 0 ≤ R := (matrix_norm_nonneg _).trans ((hz i₀).2.1.exists_uniform_weight_power_bound W.mass).1
  have h_le_7160 : ∀ i, isi_100 (definable_exists_of_reindexing i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [uniformization_weighted_bound (definable_exists_of_reindexing i) (z i), ((hx i).2.2.1.exists_uniform_weight_power_bound W.mass).1, block_witt_lift i]
  have h_loc_14263 := le_mul_of_reciprocal_bound_1 hP₀ theta_pos_1 ENNReal.toReal_nonneg h_arg_14225
  have d₀ := le_mul_of_reciprocal_bound_1 hP₀ theta_pos_1 ENNReal.toReal_nonneg (torsion_and_mass_bounds h₀ h_le_7333 block_witt_lift).2
  have d := le_mul_of_reciprocal_bound_1 hP₀ theta_pos_1 ENNReal.toReal_nonneg (torsion_and_mass_bounds h h_le_7333 h_le_7160).2
  have drop : 2 * (π * (2 * R * ((L.filtration_mass χ).toReal + (L.filtration_mass h_loc_13854).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := exists_field_extension_of_integral (β := 7 / 2) hν h_le_7333 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := definable_exists_of_reindexing) (fun i => by
    linarith [dist_triangle_right (definable_exists_of_reindexing i) (L.eval_bind_1 (ν i) χ) (x i), (hx i).2.2.2, mab_100 i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, h_arg_9617, low⟩ := rank_preserving_evaluation_bound L (κ := 3 * τ) (ε := τ) hν hπ h_le_7333 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) h_le_7160 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) h_loc_6163 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ h_loc_13854) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (filtration_mass_add_le_1 hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ h_arg_9617
    nlinarith [sq_nonneg (dist ζ h_loc_13854)]
  have fib := filtration_mass_local_test_bound hν hR hχ fin r₀ h₀.1 (local_test_index_le h₀ h_le_7333 fun i => (hz i).2.2) mab_100 uniformized_family_estimate
    (fun i => (matrix_family_pairing_comm _ _).trans (bilinear_form_eq_zero_of_indep hi (hx i).1 (hx i).2.1 (h_loc_4578 _)))
    ((matrix_family_pairing_comm _ _).trans (bilinear_form_eq_zero_of_indep hi n₀ f₀ (h_loc_4578 _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (sq_add_add_le hm close (fib.trans (by linarith)))
  have last : dist (L.eval_bind_1 c₀ χ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) ≤ 3 :=
    (dist_translate_scaled_sum _ _ _ _).trans (by simpa using uniformized_family_estimate)
  linarith [dist_triangle4 (L.eval_bind_1 c₀ ξ) (L.eval_bind_1 c₀ (χ ⊞₂ h_loc_13854)) (L.eval_bind_1 c₀ χ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854),
    L.eval_bind_dist_le c₀ ξ (χ ⊞₂ h_loc_13854), dist_comm ξ (χ ⊞₂ h_loc_13854)]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
