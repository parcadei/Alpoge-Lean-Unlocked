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


private theorem le_mul_of_reciprocal_bound_1 {ϑ P d B : ℝ} (hP : 0 ≤ P) (theta_pos_1 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd theta_pos_1).trans (by nlinarith)
private theorem sq_add_add_le {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem finite_measure_parameter_bound {π P τ ϑ R m : ℝ} {N : ℕ} {x definable_exists_of_reindexing z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ h_loc_13854 ξ : Mri_100 L.S} (hν : IntegralZeroSetBounds ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (theta_pos_1 : 1 ≤ ϑ * P) (h_inj_100 : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : siegel_uniformization_1 E) (hi : Indep E Z)
    (hx : ∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ filtration_level_condition (definable_exists_of_reindexing i) R ∧ dist (definable_exists_of_reindexing i) (x i) ≤ τ) (n₀ : mem_polar_cone_1 x₀)
    (f₀ : bou_100 E x₀) (hz : ∀ i, bou_100 Z (z i) ∧ filtration_level_condition (z i) R ∧ isi_100 (z i) ≤ m) (hχ : filtration_level_condition χ R)
    (fin : L.filtration_mass χ ≠ ∞) (h_arg_14225 : ϑ * (L.filtration_mass χ).toReal ≤ 1)
    (mab_100 : ∀ i, dist (L.eval_bind_1 (ν i) χ) (x i) ≤ 3) (uniformized_family_estimate : dist (L.eval_bind_1 c₀ χ) x₀ ≤ 3)
    (h₀ : L.weighted_filtration_condition ν ϑ z h_loc_13854) (r₀ : filtration_level_condition h_loc_13854 R)
    (h_loc_4578 : ∀ c, bou_100 Z (L.eval_bind_1 c h_loc_13854)) (h : L.weighted_filtration_condition ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ)
    (r : filtration_level_condition ξ (2 * R)) :
    dist (L.eval_bind_1 c₀ ξ) (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have h_le_7333 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.nonneg_of_filtration_level L.iterate_growth_le
  have h_loc_6163 : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left h_loc_6163 hP]
  have nz : ∀ i, isi_100 (z i) ≤ P := fun i => (((hz i).2.1.exists_uniform_weight_power_bound W.mass).1).trans h_inj_100
  have hA : ∀ i, isi_100 (definable_exists_of_reindexing i ⊞₂ z i) ≤ 2 * P := fun i => (uniformization_weighted_bound _ _).trans <| by
    linarith [(((hx i).2.2.1.exists_uniform_weight_power_bound W.mass).1).trans h_inj_100, nz i]
  have h_loc_14263 := le_mul_of_reciprocal_bound_1 hP₀.le theta_pos_1 ENNReal.toReal_nonneg h_arg_14225
  have d₀ := le_mul_of_reciprocal_bound_1 hP₀.le theta_pos_1 ENNReal.toReal_nonneg (torsion_and_mass_bounds h₀ h_le_7333 nz).2
  have d := le_mul_of_reciprocal_bound_1 hP₀.le theta_pos_1 ENNReal.toReal_nonneg (torsion_and_mass_bounds h h_le_7333 hA).2
  have h_loc_3341 : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.filtration_mass χ).toReal + (L.filtration_mass h_loc_13854).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_loc_3341 (add_le_add h_loc_14263 d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have not_countable_image_ball : ∀ i, dist (definable_exists_of_reindexing i) (L.eval_bind_1 (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (definable_exists_of_reindexing i) (x i) (L.eval_bind_1 (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.eval_bind_1 (ν i) χ), mab_100 i]
  have up := exists_field_extension_of_integral hν h_le_7333 hR (by linarith) (fun i => (hz i).2.2) hχ fin not_countable_image_ball h₀ r₀ h_loc_6163 hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, h_arg_9617, low⟩ := rank_preserving_evaluation_bound L hν hπ h_le_7333 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' h_loc_6163 <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_loc_3341 d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ h_loc_6163
  have nonproportional_of_distinct_unit_residues : dist (χ ⊞₂ h_loc_13854) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ h_loc_13854), h.2 _ (filtration_mass_add_le_1 hχ r₀ fin h₀.1).1, h₀.2 ζ h_arg_9617,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.eval_bind_dist_le c₀ ξ (χ ⊞₂ h_loc_13854)).trans_eq (dist_comm _ _)) 2
  have ske_100 : ∀ {y u : W.M.F}, mem_polar_cone_1 y → bou_100 E y → bou_100 Z u → matrix_family_bilinear_form u y = 0 := fun hy exists_map_of_commuting_action transform_polynomial_pair => by
    rw [matrix_family_pairing_comm]
    simpa using (polar_cone_of_indep hi hy (fun p _ => (bilinear_form_zero_left p).le) (by simpa using hy) exists_map_of_commuting_action
      (box_cone_and_is_closed_of_bounded_parameters E).1.zero (box_cone_and_is_closed_of_bounded_parameters Z).1.zero transform_polynomial_pair).2.1
  have b := filtration_mass_local_test_bound hν hR hχ fin r₀ h₀.1 (local_test_index_le h₀ h_le_7333 fun i => (hz i).2.2) mab_100 uniformized_family_estimate
    (fun i => ske_100 (hx i).1 (hx i).2.1 (h_loc_4578 _)) (ske_100 n₀ f₀ (h_loc_4578 _)) hε'
  have c := dist_translate_scaled_sum (L.eval_bind_1 c₀ χ) (L.eval_bind_1 c₀ h_loc_13854) x₀ (L.eval_bind_1 c₀ h_loc_13854)
  rw [dist_self, add_zero] at c
  have exi_200 := dist_triangle4 (L.eval_bind_1 c₀ ξ) (L.eval_bind_1 c₀ (χ ⊞₂ h_loc_13854)) (L.eval_bind_1 c₀ χ ⊞₂ L.eval_bind_1 c₀ h_loc_13854)
    (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (sq_add_add_le hm (a.trans nonproportional_of_distinct_unit_residues)
    (b.trans (by linarith)))
end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
