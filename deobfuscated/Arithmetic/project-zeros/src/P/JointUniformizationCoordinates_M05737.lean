module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.EndpointBoxTranslationBound_M67134
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsRightInverseMinorBound_M22128
public import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.FiniteIndexData

theorem joint_uniformization_coordinates_1 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : characteristic_locus → ∀ α, Γ α} {X : characteristic_locus → ∀ α, Δ α} (h : siegel_uniformization_1 (exi_114 A X)) :
    (∀ α, siegel_uniformization_1 fun o => (A o α, X o α)) ∧ joint_observable_condition fun α o => (A o α, X o α) := by
  have hu : siegel_uniformization_1 (fun o (α : σ) => (A o α, X o α)) :=
    FiniteIndexData.uniformization_comp_1 (f := fun p α => (p.1 α, p.2 α))
      (FiniteIndexData.uniform_fibers_of_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact joint_iff_marginals_and_independence.1 hu

theorem coordinate_modulus_scale_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (ζ : ∀ α, ResidueCellEstimate w sc (N α) (st α))
    {B : characteristic_locus → ∀ α, ZMod (Q α)} {W : characteristic_locus → ∀ α, ZMod (N α)} (h_mem_1894 : siegel_uniformization_1 (exi_114 B W)) :
    dist (Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      (Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) W ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := joint_uniformization_coordinates_1 h_mem_1894
  have hB : siegel_uniformization_1 B := (uniform_pair_iff.1 h_mem_1894).1
  have hW : siegel_uniformization_1 W := (uniform_pair_iff.1 h_mem_1894).2.1
  have hWs := (joint_iff_marginals_and_independence (E := fun α o => W o α)).1 hW
  have hBs := (joint_iff_marginals_and_independence (E := fun α o => B o α)).1 hB
  have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction B = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B o α :=
    (sum_character_eq_joint_condition w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set h_loc_24608 : ∀ α, characteristic_locus → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with h_loc_3096
  set x : σ → w.A.M.F := fun α => (J α).Y (valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B o α with hf
  have hS : ∀ α, (fun o => combine_residue_families_1 (B o) (W o) α) = valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => W o α) := by
    intro α
    funext o
    simp [combine_residue_families_1, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
  have blo_104 : Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (B o) (W o)) = prime_power_fiber_scaling_finset_sum Finset.univ x := by
    unfold Inv_100.evaluate_siegel_family
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have int_109 : Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) W = prime_power_fiber_scaling_finset_sum Finset.univ x' := rfl
  rw [blo_104, int_109]
  have hmem : ∀ α, x α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧ x' α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧
      f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := by
    intro α
    have h_loc_3686 : siegel_uniformization_1 fun o => B o α := hBs.1 α
    have h_loc_21245 : siegel_uniformization_1 fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => W o α) :=
      ((uniform_pair_iff (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [exists_uniform_adjoint_residual_bound, h])
    have h_ne_zero_275 : siegel_uniformization_1 (valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => W o α)) := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep h_loc_3686 hind
    have h_finite_53 : observable_relation (valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => W o α)) (h_loc_24608 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_ne_zero_275).mono h_finite_53, (J α).mean _ h_ne_zero_275⟩,
      ⟨((ζ α).fix _ h_loc_21245).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_loc_21245⟩,
      ⟨(bounded_parameter_set_of_loc h_loc_3686.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using Inv_100.projection_coloring_eq_zero (w := w) (1 : ℝ≥0) _ h_loc_3686
  have hxf : ∀ α, x α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_loc_9919 : ∀ α, x' α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_character_sum_le_1 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_character_sum_le_1 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_character_sum_le_1 w.A hci hxf h_loc_9919).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (h_loc_21966 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have has_deriv_at_linear_mul_difference : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ f α) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt has_deriv_at_linear_mul_difference
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem exists_endpoint_ball_exponent (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (N α) (st α)) (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData →
      multiplicity_scale_condition e N (|u| * PrimeToLevelData) 1 →
      FiniteIndexData.SquareCornerBounds (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N) (siegel_family_product e (fun α => (ζ α).toInv_100) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u _ ζ PrimeToLevelData h_le_5412 weight_difference_bound Z int_109
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have h_le_5239 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := h_loc_4613.hundred_le_Q
  have h_le_4308 : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) (h_le_5239 α)
  have h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (h_loc_4613.pointwise_pos α).trans (by linarith)
  obtain ⟨B', hB', h_loc_24924⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (Q α)) int_109.1
  have h_mem_481 : siegel_uniformization_1 (exi_114 B' Z) := uniform_pair_iff.2 ⟨hB', int_109, h_loc_24924⟩
  obtain ⟨B, h_mem_1894, hrel, h_diff_80⟩ := ModularProbability.endpoint_box_translation_bound w e u h_le_5412 hT weight_difference_bound h_le_4308 B' Z h_mem_481
  have hB : siegel_uniformization_1 B := (uniform_pair_iff.1 h_mem_1894).1
  have h_le_7942 : Indep Z B :=
    ((uniform_pair_iff.1 h_mem_1894).2.2.mono (fun o o' h => h) (fun o o' h => (e.finite_polynomial_system_estimate u).injective h)).symm
  have hcell : (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z =
      filtration_level_condition_bounded_filtration_map Z (Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (B o) (e.finite_polynomial_system_estimate u (Z o))) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
    rw [box_siegel_family_1, Inv_100.proj_coordinate_eq _ B' Z h_mem_481]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o))) = fun o => combine_residue_families_1 (B o) (e.finite_polynomial_system_estimate u (Z o)) :=
      funext hrel
    show filtration_level_condition_bounded_filtration_map Z (Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o) = _
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  have h_loc_8811 : mem_polar_cone_1 ((siegel_family_product e (fun α => (ζ α).toInv_100) u).Y Z) :=
    mem_polar_cone_of_action_eq_zero ((siegel_family_product e (fun α => (ζ α).toInv_100) u).mean Z int_109)
  have h_loc_16477 : filtration_level_condition_bounded_filtration_map Z (Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) (fun o => e.finite_polynomial_system_estimate u (Z o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) = Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) (fun o => e.finite_polynomial_system_estimate u (Z o)) :=
    ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_filtration_map_add_smul w.A.toNormalizedMeasureAction int_109.1 hB.1 h_le_7942 h_loc_8811 ((siegel_family_product e (fun α => (ζ α).toInv_100) u).fix Z int_109) 1
  show dist ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ((siegel_family_product e (fun α => (ζ α).toInv_100) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) (fun o => e.finite_polynomial_system_estimate u (Z o))) ≤ _
  rw [← h_loc_16477]
  refine (SiegelGeneratorStep.dist_filtration_map_le_2 Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (P ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := fun P => by
    rw [one_smul, one_smul]
    exact (dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := coordinate_modulus_scale_bound h_le_5239 h_loc_21966 J ζ h_mem_1894
  refine (dist_triangle _ (Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (B o) (e.finite_polynomial_system_estimate u (Z o))) ⊞₂
    (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log PrimeToLevelData / PrimeToLevelData)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) adj_101.le
  calc dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1
