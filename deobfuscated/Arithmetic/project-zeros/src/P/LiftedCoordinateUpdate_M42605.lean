module

public import P.InjectiveFiberMapEstimate_M13121
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.BoundedParameterSetOfLoc_M68071
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183
public import P.IndependentPairApproximation_M17583
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ApproximationExponentLe_M83637
public import P.TruncatedOrbitApproximation_M26034

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidues_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section uniform_derivation_property
variable {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem symm_lo_apply (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [endpoint_order_condition.lo]

theorem inverse_upper_place (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [endpoint_order_condition.up]

theorem not_residue_index_up (π : Pl) : ¬ e.residue_index_condition_1 (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [endpoint_order_condition.lo, endpoint_order_condition.up] at this

theorem lo_injective {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [endpoint_order_condition.lo] using this

variable {M : σ → ℕ}

theorem residue_update_at_lower_index (c : Pl → ℤ) (b : Box M) (π : Pl) :
    single_variable_substitution e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [single_variable_substitution, symm_lo_apply]

theorem substitution_eq_self_off_support (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.residue_index_condition_1 α) : single_variable_substitution e 1 c b α = b α := by
  unfold single_variable_substitution
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [endpoint_order_condition.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem transform_box_substitution_one (c : Pl → ℤ) (b : Box M) : e.transform_box (single_variable_substitution e 1 c b) = e.transform_box b := by
  funext α
  unfold endpoint_order_condition.transform_box
  split_ifs with hα
  · rfl
  · exact substitution_eq_self_off_support e c b hα

theorem lifted_coordinate_update (c : Pl → ℤ) (b : Box M) (π : Pl) : single_variable_substitution e 1 c b (e.up π) = b (e.up π) :=
  substitution_eq_self_off_support e c b (not_residue_index_up e π)

theorem substitution_zero (b : Box M) : single_variable_substitution e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold single_variable_substitution
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem substitution_add (c c' : Pl → ℤ) (b : Box M) :
    single_variable_substitution e 1 c' (single_variable_substitution e 1 c b) = single_variable_substitution e 1 (c + c') b := by
  funext α
  unfold single_variable_substitution
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end uniform_derivation_property

section Step
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)
  {M m : σ → ℕ}

def box_translation (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  single_variable_substitution e 1 (fun π' => if π' = π then infinite_place_bounds_1 (e.transform_box b, e.transform_box d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem coordinate_shift_inverse_1 (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    box_translation e π (fun c => -infinite_place_bounds_1 c) (box_translation e π infinite_place_bounds_1 b d) d = b := by
  unfold box_translation
  rw [transform_box_substitution_one, substitution_add]
  convert substitution_zero e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def box_shift_equiv (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (box_translation e π infinite_place_bounds_1 c.1 c.2, c.2)
  invFun c := (box_translation e π (fun c' => -infinite_place_bounds_1 c') c.1 c.2, c.2)
  left_inv c := by simp only [coordinate_shift_inverse_1]
  right_inv c := by
    have := coordinate_shift_inverse_1 e π (fun c' => -infinite_place_bounds_1 c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem coordinate_shift_family [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : characteristic_locus → Box M} {X : characteristic_locus → Box m} (hBX : siegel_uniformization_1 (exi_114 B X)) (π : Pl)
    (infinite_place_bounds_1 : Box M × Box m → ℤ) : siegel_uniformization_1 (exi_114 (fun o => box_translation e π infinite_place_bounds_1 (B o) (X o)) X) :=
  siegel_uniformization_1.comp hBX (FiniteIndexData.uniform_fibers_of_equiv (box_shift_equiv e π infinite_place_bounds_1))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_shift_apply_lo (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    box_translation e π infinite_place_bounds_1 b d (e.lo π) = b (e.lo π) + ((infinite_place_bounds_1 (e.transform_box b, e.transform_box d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [box_translation, residue_update_at_lower_index]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem coordinate_shift_of_ne (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    box_translation e π infinite_place_bounds_1 b d α = b α := by
  by_cases h : e.residue_index_condition_1 α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [box_translation, residue_update_at_lower_index, hπ]
  · exact substitution_eq_self_off_support e _ b h

end Step

section dyadic_multivariate_degree_condition
variable {w : com_125.FlatUltrafilterModel} {Γ₁ h_loc_8158 h_arg_14329 : Type}

theorem polar_cone_estimate {Z₁ : characteristic_locus → Γ₁} {AnalyticActionHypotheses : characteristic_locus → h_loc_8158} {hypersurface_coefficients : characteristic_locus → h_arg_14329} (hind : Indep Z₁ (exi_114 AnalyticActionHypotheses hypersurface_coefficients))
    (hbx : Indep AnalyticActionHypotheses hypersurface_coefficients) {L valuation_filtration_piece IsQuasiperiodicLift y ThetaLevelHypotheses : w.A.M.F} (padic_prime_ideal : mem_polar_cone_1 L) (fL : PrimeLocalAnalysis.bou_100 Z₁ L) (h_arg_1864 : mem_polar_cone_1 valuation_filtration_piece)
    (h_loc_23511 : mem_polar_cone_1 IsQuasiperiodicLift) (h_loc_9548 : mem_polar_cone_1 (valuation_filtration_piece ⊞₂ IsQuasiperiodicLift)) (h_loc_15788 : PrimeLocalAnalysis.bou_100 AnalyticActionHypotheses valuation_filtration_piece) (h_loc_19444 : PrimeLocalAnalysis.bou_100 AnalyticActionHypotheses IsQuasiperiodicLift)
    (exists_map_of_commuting_action : PrimeLocalAnalysis.bou_100 hypersurface_coefficients y) (h_loc_23288 : PrimeLocalAnalysis.bou_100 hypersurface_coefficients ThetaLevelHypotheses) :
    L ⊞₂ valuation_filtration_piece ⊞₂ IsQuasiperiodicLift ⊞₂ (y ⊞₂ ThetaLevelHypotheses) = L ⊞₂ (IsQuasiperiodicLift ⊞₂ ThetaLevelHypotheses) ⊞₂ (valuation_filtration_piece ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, PrimeLocalAnalysis.bou_100 AnalyticActionHypotheses v → PrimeLocalAnalysis.bou_100 (exi_114 AnalyticActionHypotheses hypersurface_coefficients) v := fun h =>
    bou_100.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, PrimeLocalAnalysis.bou_100 hypersurface_coefficients v → PrimeLocalAnalysis.bou_100 (exi_114 AnalyticActionHypotheses hypersurface_coefficients) v := fun h =>
    bou_100.mono h fun _ _ hh => congrArg Prod.snd hh
  have valuation_det_le_of_span := (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) (exi_114 AnalyticActionHypotheses hypersurface_coefficients)).1
  rw [← (indep_dist_and_assoc hind padic_prime_ideal fL (fb h_loc_15788) (fb h_loc_19444)).2,
    ← (indep_dist_and_assoc hind padic_prime_ideal fL (valuation_det_le_of_span.box _ (fb h_loc_15788) _ (fb h_loc_19444)) (valuation_det_le_of_span.box _ (fx exists_map_of_commuting_action) _ (fx h_loc_23288))).2,
    ← (polar_cone_of_indep hbx h_arg_1864 h_loc_23511 h_loc_9548 h_loc_15788 h_loc_19444 exists_map_of_commuting_action h_loc_23288).2.2, binary_sum_comm (valuation_filtration_piece ⊞₂ y),
    (indep_dist_and_assoc hind padic_prime_ideal fL (valuation_det_le_of_span.box _ (fb h_loc_19444) _ (fx h_loc_23288)) (valuation_det_le_of_span.box _ (fb h_loc_15788) _ (fx exists_map_of_commuting_action))).2]

end dyadic_multivariate_degree_condition

section h_arg_13514
variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : endpoint_order_condition Pl h_arg_11590 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem box_shift_uniform_bound {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.InvariantPairApproximation sc (M α) (st' α)) (y₀ : Inv_100 w (Box m))
    {B : characteristic_locus → Box M} {X : characteristic_locus → Box m} (hBX : siegel_uniformization_1 (exi_114 B X)) (π : Pl) (infinite_place_bounds_1 : Box M × Box m → ℤ)
    (hκ : ∀ c, |(infinite_place_bounds_1 c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (exi_114 (fun o => e.transform_box (B o)) (fun o => e.transform_box (X o))) ≤ sc.G) :
    dist ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y B ⊞₂ (square_corner_bounds_map 1 e.transform_box y₀).Y X)
      ((square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)).Y (fun o => box_translation e π infinite_place_bounds_1 (B o) (X o)) ⊞₂
        (square_corner_bounds_map 1 e.transform_box y₀).Y X) ≤
      50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : characteristic_locus → Box M := fun o => box_translation e π infinite_place_bounds_1 (B o) (X o) with hB'
  have hB'X : siegel_uniformization_1 (exi_114 B' X) := coordinate_shift_family e hBX π infinite_place_bounds_1
  have hB : siegel_uniformization_1 B := hBX.exists_level_three_translate
  have hX : siegel_uniformization_1 X := hBX.snd
  have hB' : siegel_uniformization_1 B' := hB'X.exists_level_three_translate
  let h_loc_17873 : characteristic_locus → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let h_loc_23561 : characteristic_locus → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have commuting_matrix_polynomial_relation : siegel_uniformization_1 (exi_114 (fun o => B o β) h_loc_17873) := siegel_uniformization_1.comp hBX (FiniteIndexData.uniform_fibers_of_equiv sp)
  have h_loc_25176 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = h_loc_17873 := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact coordinate_shift_of_ne e π infinite_place_bounds_1 (B o) (X o) γ.2
  have h_loc_15016 : siegel_uniformization_1 (exi_114 (fun o => B' o β) h_loc_17873) := by
    have := siegel_uniformization_1.comp hB'X (FiniteIndexData.uniform_fibers_of_equiv sp)
    rw [← h_loc_25176]
    exact this
  have hind : Indep (fun o => B o β) h_loc_17873 := commuting_matrix_polynomial_relation.alg_100
  have h_inj_21 : Indep (fun o => B' o β) h_loc_17873 := h_loc_15016.alg_100
  have h_le_1006 : siegel_uniformization_1 (fun o => B o β) := commuting_matrix_polynomial_relation.exists_level_three_translate
  have h_loc_1399 : siegel_uniformization_1 (fun o => B' o β) := h_loc_15016.exists_level_three_translate
  have hBc := (joint_iff_marginals_and_independence (E := fun α o => B o α)).1 hB
  have h_le_3040 := (joint_iff_marginals_and_independence (E := fun α o => B' o α)).1 hB'
  have hbx : Indep h_loc_23561 X := Indep.mono hBX.alg_100 (fun ω ω' h => by simp only [h_loc_23561, h]) fun _ _ h => h
  have h_le_5932 : observable_relation (fun o => e.transform_box (B o)) h_loc_23561 := by
    intro ω ω' h
    funext α
    unfold endpoint_order_condition.transform_box
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have h_loc_22711 : observable_relation (fun o => e.transform_box (X o)) X := fun _ _ h => by simp only [h]
  have h_loc_2154 : Loc (fun o => e.transform_box (B o)) := hB.1.comp e.transform_box
  have location : Loc (fun o => e.transform_box (X o)) := hX.1.comp e.transform_box
  have h_loc_20369 : Indep (fun o => e.transform_box (B o)) (fun o => e.transform_box (X o)) :=
    Indep.mono hBX.alg_100 (fun _ _ h => by simp only [h]) h_loc_22711
  have hW' : (fun o => e.transform_box (B' o)) = fun o => e.transform_box (B o) := funext fun o => transform_box_substitution_one e _ _
  have analytic_compatibility_1 : observable_relation (exi_114 (fun o => e.transform_box (B o)) (fun o => e.transform_box (X o))) h_loc_17873 := by
    intro ω ω' h
    have h1 : h_loc_23561 ω = h_loc_23561 ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (h_le_5932 ω ω' h1) (h_loc_22711 ω ω' h2)
  have sub_one_annihilates_and_commutes_ad : ∀ α (hα : α ≠ β), PrimeLocalAnalysis.bou_100 h_loc_23561 ((J' α).Y fun o => B o α) := fun α hα =>
    bou_100.mono ((J' α).toEquivariantApproximation.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have h_loc_15205 : prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold prime_power_fiber_scaling_finset_sum
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => coordinate_shift_of_ne e π infinite_place_bounds_1 (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : characteristic_locus → Box M), siegel_uniformization_1 B₀ → prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (joint_iff_marginals_and_independence (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toEquivariantApproximation.preserved_under_nonneg_shift w (hc.1 α), (J' α).toEquivariantApproximation.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact uniformized_polar_family_bound hK (Finset.notMem_erase β _) fun i _ => hxK i
  set valuation_filtration_piece := prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with h_arg_9770
  have h_loc_15788 : PrimeLocalAnalysis.bou_100 h_loc_23561 valuation_filtration_piece := (box_cone_and_is_closed_of_bounded_parameters h_loc_23561).1.prime_power_fiber_scaling_finset_sum fun α hα => sub_one_annihilates_and_commutes_ad α (Finset.ne_of_mem_erase hα)
  have h_loc_24084 : Mri_100.mul_volume_ball_le_lintegral_of_circle_average valuation_filtration_piece = 0 :=
    projection_finset_sum_eq_zero _ _ fun α _ => (J' α).toEquivariantApproximation.mean _ (hBc.1 α)
  have h_loc_23511 := mem_polar_cone_of_local (W := w.A.toNormalizedMeasureAction) h_loc_2154
  have h_loc_3209 := mem_polar_cone_of_local (W := w.A.toNormalizedMeasureAction) location
  have h_loc_9548 : mem_polar_cone_1 (valuation_filtration_piece ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (B o)) :=
    mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, h_loc_24084, h_loc_23511.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_19444 : PrimeLocalAnalysis.bou_100 h_loc_23561 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (B o)) := bou_100.mono (bounded_parameter_set_of_loc h_loc_2154) h_le_5932
  have h_loc_23288 : PrimeLocalAnalysis.bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (X o)) := bou_100.mono (bounded_parameter_set_of_loc location) h_loc_22711
  have exists_map_of_commuting_action : PrimeLocalAnalysis.bou_100 X (y₀.Y X) := y₀.fix X hX
  have valuation_aeval_eq_one_map := polar_cone_estimate (AnalyticActionHypotheses := h_loc_23561) (hypersurface_coefficients := X) hind hbx ((J' β).toEquivariantApproximation.preserved_under_nonneg_shift w h_le_1006)
    ((J' β).toEquivariantApproximation.fix _ h_le_1006) (mem_polar_cone_of_action_eq_zero h_loc_24084) h_loc_23511 h_loc_9548 h_loc_15788 h_loc_19444 exists_map_of_commuting_action h_loc_23288
  have scaled_matrix_intertwining := polar_cone_estimate (AnalyticActionHypotheses := h_loc_23561) (hypersurface_coefficients := X) h_inj_21 hbx ((J' β).toEquivariantApproximation.preserved_under_nonneg_shift w h_loc_1399)
    ((J' β).toEquivariantApproximation.fix _ h_loc_1399) (mem_polar_cone_of_action_eq_zero h_loc_24084) h_loc_23511 h_loc_9548 h_loc_15788 h_loc_19444 exists_map_of_commuting_action h_loc_23288
  rw [← (independent_sum_and_orthogonality h_loc_20369).1] at valuation_aeval_eq_one_map scaled_matrix_intertwining
  have hshift : (fun o => B' o β) = valuation_of_directional_difference (fun o => B o β)
      (infinite_place_bounds_1 ∘ exi_114 (fun o => e.transform_box (B o)) (fun o => e.transform_box (X o))) := by
    funext o
    exact box_shift_apply_lo e π infinite_place_bounds_1 (B o) (X o)
  show dist ((prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (X o)))
    ((prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.transform_box (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', h_loc_15205, hW', valuation_aeval_eq_one_map, scaled_matrix_intertwining]
  refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w (J' β) h_le_1006 (h_loc_2154.exi_114 location)
    (Indep.mono hind (fun _ _ h => h) analytic_compatibility_1) hH infinite_place_bounds_1 ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have first_period_eq : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ first_period_eq.ne']
    exact hκ c


end h_arg_13514
end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidues_2
