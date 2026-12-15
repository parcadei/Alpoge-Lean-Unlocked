module
public import P.FiniteMeasureScaleBounds_M81327
import P.ExistsRatOfHeightBound_M64312
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.WeightedExceptionBound_M46911
import P.DistResidueMapLe_M30227
import P.PairingSingletonEqIntegral_M94734
import P.BoundedMultiplierOfCellBounds_M26407
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsColumnChoiceForDetProduct_M70893
import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem weighted_fiber_rational_estimate {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.WeightedFiberEstimate x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (module_condition_of_valuation_and_aut : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (h_le_3447 : η ≤ 1) :
    w.WeightedFiberEstimate (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  obtain ⟨h1, h_le_2782, hS, prime_bound_le, hinv, level_ne_one, h_le_6691⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h5 := hr.succ_pow_five_le_majorant
  have hδ1 := hr.inv_le_one_1
  have h_lt_505 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_6374 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ prime_bound_le]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prime_bound_le)).trans (by linarith)
  have h_le_1556 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  set RationalSymplecticTransport := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_515 : 0 ≤ RationalSymplecticTransport := by positivity
  have h_le_8732 : RationalSymplecticTransport ≤ 100 * S₁ ^ 3 := by
    have : RationalSymplecticTransport ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_le_7914 : ρ * RationalSymplecticTransport ≤ 100 * S₁ ^ 4 := by
    calc ρ * RationalSymplecticTransport ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_le_8732 h_lt_515 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_loc_19218 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have integral_polynomial_data_1 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_loc_20888 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS hη h_le_3447 (by linarith) (by linarith) (by linarith)
    (by linarith) h_loc_20888 hr' (IsRat.smul w.exists_bihomogeneous_coordinates hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * RationalSymplecticTransport = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_lt_325 : 0 ≤ Real.log S := by linarith
    have h_le_3817 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_loc_19667 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * RationalSymplecticTransport + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_loc_19667 level_ne_one (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * RationalSymplecticTransport + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_lt_325
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := MetricCone.dist_translate_scaled_sum r (ρ • s) x (ρ • v)
    rw [MetricCone.dist_smul_smul] at e1
    have e2 := mul_le_mul_of_nonneg_left module_condition_of_valuation_and_aut h_lt_505
    have spe_100 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem bounded_parameter_smul_estimate {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (h_le_3447 : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {x : w.A.M.F} (hx : bou_100 X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.WeightedFiberEstimate x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.WeightedFiberEstimate (mat_100 w.A.toNormalizedMeasureAction θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, h_le_2782, hS, prime_bound_le, hinv, level_ne_one, h_le_6691⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h5 := hr.succ_pow_five_le_majorant
  have hδ1 := hr.inv_le_one_1
  have h_le_6265 := hr.derivation_bound_of_gauss_valuation
  have hind : PrimeLocalAnalysis.Indep X (fun _ : characteristic_locus => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [FiniteMeasureModels.probability_eq_one_of_forall (A := fun ω => (fun _ : characteristic_locus => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact FiniteMeasureModels.frame_matrix_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hX hind
  have h_loc_11894 : mat_100 w.A.toNormalizedMeasureAction θ x = filtration_level_condition_bounded_filtration_map X (x ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) := signed_indicator_eq_and_abs hB hx θ
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ σ := by
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ^ 2 ≤ σ ^ 2 := by rw [local_value_sq_eq hX.1, siegel_uniformization_1.H hX]; exact hH
    nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)]
  have hnN : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
    have ho : B.top w.A.toNormalizedMeasureAction ⊞₂ B.exi_106 w.A.toNormalizedMeasureAction = 0 := FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B
    have e := dist_add_right_1 (B.top w.A.toNormalizedMeasureAction) (B.exi_106 w.A.toNormalizedMeasureAction)
    rw [ho] at e
    have e2 := dist_add_right_1 (0 : w.A.M.F) (B.top w.A.toNormalizedMeasureAction)
    rw [zero_box_add_1] at e2
    rw [← e, dist_comm, e2, FilteredNilpotentGenerators.Is.top hB]
  have h_loc_6181 : ((configuration_space.finite_family_element ⊤ B.I).move B.g.1).EventualResidueModel := (eventual_residue_model_top B.I).move B.g.2
  have hneg : B.exi_106 w.A.toNormalizedMeasureAction = w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ B.I).move B.g.1) := by
    rw [FilteredNilpotentGenerators.exi_106, finite_coordinate_element]
    exact smul_eq_move_of_eventual_residue_model B.g (eventual_residue_model_top B.I)
  obtain ⟨s, hs, module_condition_of_valuation_and_aut, -⟩ := exists_rat_approx_of_uniform_box_bounds w.exists_bihomogeneous_coordinates h_loc_6181 hσ prime_bound_le hδ1 (by
    show isi_100 (w.A.toNormalizedMeasureAction.F _) ≤ σ
    rw [← hneg, hnN]; exact h_loc_12245)
  rw [← hneg] at module_condition_of_valuation_and_aut
  have hlt_103 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_mem_2507 : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_le_2782) hη
  have h_le_1556 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  have h_lt_515 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := weighted_fiber_rational_estimate hr h (by linarith) hD θ hθ hσ h_loc_6297 hs module_condition_of_valuation_and_aut h_mem_2507 h_le_3447
  have h_lt_325 : 0 ≤ Real.log S := by linarith
  have h_le_1693 : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have hlo_139 : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq hlo_139
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this h_lt_325
  have hA2 := local_weighted_fiber_estimate_1 hr hA1 (by linarith) (by nlinarith) hX.1 hη h_le_3447
  rw [h_loc_11894]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have h_le_825 : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have h_le_2079 : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have h_le_4474 : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1
