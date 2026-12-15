import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.BoundOfDisjointPrimeSupports_M79233
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ArithmeticAction_M35644

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.TranslatedFrame
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.IntegralZeroSetBounds

theorem transfer_comp_filtration {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : Mri_100.ThresholdIndexedPath φ) (hc : Continuous φ) (x : Mri_100 L) :
    Mri_100.ultraproduct_order_hom_transfer f wed_100 ht (Mri_100.comp φ h x) = Mri_100.comp φ h (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht x) := by
  ext a
  rw [Mri_100.map_filtration_step]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [Mri_100.IntegralBounds_1.step_comp_eq_top h _ h1, Mri_100.IntegralBounds_1.step_comp_eq_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [Mri_100.IntegralBounds_1.step_comp_eq_bot h _ h2,
        Mri_100.IntegralBounds_1.step_comp_eq_bot h _ h2,
      Mri_100.map_bot_eq_bot f wed_100]
  push_neg at h1 h2
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := h1
  obtain ⟨evr_100, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨exi_122, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 analytic_polynomial_condition_of_special_linear)⟩
  have eva_108 : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨evr_100, hb1⟩
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := nonvanishing_on_closed_ball_of_frequently.csInf_mem eva_108 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [Mri_100.IntegralBounds_1.step_comp_of_threshold h _ hiff, Mri_100.IntegralBounds_1.step_comp_of_threshold h _ hiff]
  all_goals exact rfl

theorem continuous_family_bound : modular_orbit_of_residue_conditions := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_loc_24806
    obtain ⟨hs, hc⟩ := hM P hP h_loc_24806.2
    have hle_121 := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_loc_24806.1 _ hle_121⟩
    rw [hw P hP _ g hle_121.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem finite_sum_continuity_criterion : prime_reduction_of_residue_conditions := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at h_loc_24806
    obtain ⟨⟨hP1, hP2⟩, h_loc_4302⟩ := h_loc_24806
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).aeval_preserves_congruence g (u ⊞₂ u') = u ⊞₂ u'
      rw [NormalizedMeasureAction.action_map_add]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP h_loc_4302).2.1
      have uniform_arithmetic_bounds := Ari_102.MetricCone.dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') u u'
      have exi_200 := dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (u ⊞₂ u')
      linarith

theorem compact_family_estimate : prime_modulus_of_measure_and_prime_residue := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_loc_24806 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).aeval_preserves_congruence g (ξ • u) = ξ • u
    rw [NormalizedMeasureAction.permutation_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Ari_102.MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem continuous_selection_bound : closure_condition_2 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_loc_24806 E hE
  refine ⟨u, hu, ?_⟩
  have exists_eval_growth_lipschitz : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
    simpa using (Ari_102.DenseRationalPlaceSystem.dist_map_to_residue_field_le (A := A) P).dist_le_mul y' y
  have exi_200 := dist_triangle (A.map_105 P y') (A.map_105 P y) u
  linarith

theorem finite_cover_estimate : terminal_condition_1 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_loc_24806 E hE
  refine ⟨Mri_100.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := transfer_comp_filtration (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).ratio_multiplier_eq g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (Mri_100.comp φ hφ) (hu g hg))
  · have e1 : A.map_105 P (Mri_100.comp φ hφ y) = Mri_100.comp φ hφ (A.map_105 P y) :=
      transfer_comp_filtration (A.red P (ι := Unit)) (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P) hφ hL.continuous y
    rw [e1]
    refine ((Mri_100.lipschitz_with_comp hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.TranslatedFrame
