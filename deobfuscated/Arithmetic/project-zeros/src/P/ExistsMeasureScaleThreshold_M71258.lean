module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.PowerWindowEndpointBound_M27074
public import P.UniformEndpointScaleEstimate_M67767
public import P.SiegelProjectionBound_M30320
public import P.ProjCoordinateEq_M26956
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem sqrt_error_le_inv {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have exc_101 : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have h_loc_11712 : 1 ≤ P * t := by nlinarith
  have harnack_imaginary_part : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ h_loc_11712
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have height_pair_one : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ height_pair_one]
    nlinarith
  have combine_arithmetic_bounds : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt combine_arithmetic_bounds
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left harnack_imaginary_part ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one exc_101]
    linarith
  have abv_100 : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem exists_measure_scale_threshold_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
        dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
            witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
          ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := PrimeModularMeasure.exists_uniform_galois_scale_exponent hS (2 * c₁ + 4)
  obtain ⟨c₃, h_loc_15221⟩ := PrimeModularMeasure.uniform_endpoint_scale_estimate hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_mem_481
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_mem_481
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, h_loc_6077, hd⟩ :=
    h_loc_15221 c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_mem_481
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have hB' : siegel_uniformization_1 B' := (uniform_pair_iff.1 h_mem_481).1
  have hV : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) :=
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ h_mem_481
  set a := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with h_arg_263
  have ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0 := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).mean _ hV
  have period_pairing_add_left_1 : bou_100 (exi_114 B' Z) a := by
    refine ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    show combine_residue_families_1 (B' ω) (Z ω) = combine_residue_families_1 (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z = filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
    unfold box_siegel_family_1
    rw [Inv_100.proj_coordinate_eq _ B' Z h_mem_481]
    show filtration_level_condition_bounded_filtration_map Z (a ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') = _
    rw [one_smul]
  have h_loc_6021 := (ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.siegel_projection_bound w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha period_pairing_add_left_1 ha₂ h_loc_6077 hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : Ari_102.PrimeLocalAnalysis.H B' ≤ sc.T ^ 2 := by
    rw [entropy_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_le_8393 : Real.sqrt (Ari_102.PrimeLocalAnalysis.H B') ≤ sc.T :=
    calc Real.sqrt (Ari_102.PrimeLocalAnalysis.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine h_loc_6021.trans ?_
  have ten_101 : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [ten_101]
  exact sqrt_error_le_inv hT (one_le_pow₀ pol_110) (Real.sqrt_nonneg _) h_le_8393

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1
