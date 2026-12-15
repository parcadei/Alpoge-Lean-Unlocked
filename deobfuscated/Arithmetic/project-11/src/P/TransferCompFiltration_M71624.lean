import P.AlmostSuperadditiveObservable_M38825
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.BoundOfDisjointPrimeSupports_M79233
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ArithmeticAction_M35644
import P.ValuationNormConditionHolds_M81101

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem transfer_comp_filtration {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : Mri_100.ThresholdIndexedPath φ) (hc : Continuous φ) (x : Mri_100 L) :
    Mri_100.ultraproduct_order_hom_transfer f wed_100 ht (Mri_100.comp φ h x) = Mri_100.comp φ h (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht x) := by
  ext a
  rw [Mri_100.map_filtration_step]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [Mri_100.IntegralBounds_1.step_comp_eq_top h _ h1, Mri_100.IntegralBounds_1.step_comp_eq_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [Mri_100.IntegralBounds_1.step_comp_eq_bot h _ h2,
      Mri_100.IntegralBounds_1.step_comp_eq_bot h _ h2, Mri_100.map_bot_eq_bot f wed_100]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [Mri_100.IntegralBounds_1.step_comp_of_threshold h _ hiff, Mri_100.IntegralBounds_1.step_comp_of_threshold h _ hiff]
  rfl

theorem modular_estimate_of_continuity (hV : auxiliary_arithmetic_condition_1) : modular_reduction_condition_6 := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at h_loc_24806
  obtain ⟨hs, hc⟩ := hM P hP h_loc_24806.2
  have hle_121 := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_loc_24806.1 _ hle_121⟩
  rw [hw P hP _ g hle_121.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem finite_configuration_of_continuity (hR : meromorphic_valuation_condition_2.modular_matrix_and_residue_cover_conditions) : modular_measure_bound := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.residue_scale := by gcongr
  simp only [Finset.mem_union, not_or] at h_loc_24806
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := h_loc_24806
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).aeval_preserves_congruence g (u ⊞₂ u') = u ⊞₂ u'
    rw [NormalizedMeasureAction.action_map_add]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have uniform_arithmetic_bounds := Ari_102.MetricCone.dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') u u'
    have exi_200 := dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (u ⊞₂ u')
    linarith

theorem continuous_configuration_estimate : algebraic_coordinate_condition_smul := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_loc_24806 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).aeval_preserves_congruence g (ξ • u) = ξ • u
    rw [NormalizedMeasureAction.permutation_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Ari_102.MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem continuous_finite_selection : algebraic_coordinate_condition_of_dist_le := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP h_loc_24806 E hE
  refine ⟨u, hu, ?_⟩
  have exists_eval_growth_lipschitz : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
    simpa using (Ari_102.DenseRationalPlaceSystem.dist_map_to_residue_field_le (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.map_105 P y') (A.map_105 P y) u]

theorem continuous_finite_bound : modular_compatibility_condition_1 := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_loc_24806 E hE
  refine ⟨Mri_100.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (transfer_comp_filtration ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).ratio_multiplier_eq g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (Mri_100.comp φ hφ) (hu g hg))
  · have h_loc_10644 : A.map_105 P (Mri_100.comp φ hφ y) = Mri_100.comp φ hφ (A.map_105 P y) :=
      transfer_comp_filtration (A.red P (ι := Unit)) (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P) hφ hL.continuous y
    rw [h_loc_10644]
    simpa using ((Mri_100.lipschitz_with_comp hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end ExplicitBounds_1.PrimeConfigurations
