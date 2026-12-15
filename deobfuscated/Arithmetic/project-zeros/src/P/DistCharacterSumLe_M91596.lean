module

public import P.InjectiveFiberMapEstimate_M13121
public import P.IndependentFactorEstimate_M13521
public import P.SumCharacterMap_M52599
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.BoundedParameterSetAtZero_M54249
public import P.SumEquivPairs_M52609
public import P.FiltrationEstimateOfIndep_M23301
public import P.SumCharacterEqJointCondition_M70864
public import P.SiegelUniformizationUnitShear_M44414
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueMatrix_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets ExtendedRiemannHypothesis_1.ModularBlocks

theorem dist_character_sum_le_2 {w : com_125.FlatUltrafilterModel} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem character_sum_sum_elim {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 : Type} [Fintype Pl] [Fintype h_arg_11590] {K : Set w.A.M.F}
    (hK : AdditivePairingCone K) (x : Pl → w.A.M.F) (y : h_arg_11590 → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim x y) = prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ y := by
  have hxK : prime_power_fiber_scaling_finset_sum Finset.univ x ∈ K := com_125.finset_sum_mem hK _ fun π _ => hx π
  have hlo_123 : prime_power_fiber_scaling_finset_sum Finset.univ y ∈ K := com_125.finset_sum_mem hK _ fun i _ => hy i
  have h2 := sum_univ_fin_two ![prime_power_fiber_scaling_finset_sum Finset.univ x, prime_power_fiber_scaling_finset_sum Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.sum_character_congr (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact hlo_123
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [PrimeAverages.polar_family_comparison_1 hK hz fun π _ => hx π, PrimeAverages.polar_family_comparison_1 hK hz fun i _ => hy i]

def endpoint_sum_map {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) : Pl ⊕ h_arg_11590 → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem endpoint_transformed_modulus_bound {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)]
    (h_loc_11852 : e.AuxiliarySizeBounds a Q) (J' : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))) (h_loc_19163 : ∀ π, Inv_100 w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q), siegel_uniformization_1 X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (h_loc_19163 π).Y (fun o => lower_endpoint_residue e a π (X o))) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))) ≤ e₁) :
    SquareCornerBounds (square_corner_bounds_map 1 e.transform_box (box_index_data e h_loc_11852 J' h_loc_19163)) (square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (joint_iff_marginals_and_independence (E := fun α o => X o α)).mp hX
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := hU.1
  have hG : siegel_uniformization_1 fun o => rel_index_bound_and_finite_cover e (e.skew_adjoint_of_hermitian_contraction a Q) (X o) := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (box_fiber_equiv e (e.skew_adjoint_of_hermitian_contraction a Q))
  have hB := (joint_iff_marginals_and_independence (E := fun β o => rel_index_bound_and_finite_cover e (e.skew_adjoint_of_hermitian_contraction a Q) (X o) β)).mp hG
  set Z : ∀ β, characteristic_locus → FilteredNilpotentGenerators e (e.skew_adjoint_of_hermitian_contraction a Q) β := fun β o => rel_index_bound_and_finite_cover e (e.skew_adjoint_of_hermitian_contraction a Q) (X o) β with h_arg_7554
  have h_loc_18991 : joint_observable_condition Z := hB.2
  have h_loc_24993 : ∀ π, observable_relation (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have h_loc_10216 : ∀ π, observable_relation (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have h_loc_9326 : ∀ π, observable_relation (fun o => lower_endpoint_residue e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := h_loc_24993 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := h_loc_10216 π ω ω' hω
    simp only [lower_endpoint_residue, endpoint_order_condition.box_place_index, h1, h2]
  have fId : ∀ i, observable_relation (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with h_arg_9824
  set block_diagonal_adjoint : Pl → w.A.M.F := fun π => (h_loc_19163 π).Y fun o => lower_endpoint_residue e a π (X o) with h_arg_8791
  have h_loc_4743 : ∀ α, bou_100 (fun o => X o α) (u α) := fun α => (J' α).fix _ (h_loc_8274 α)
  have hum : ∀ α, (u α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α => (J' α).mean _ (h_loc_8274 α)
  have h_loc_20966 : ∀ π, siegel_uniformization_1 fun o => lower_endpoint_residue e a π (X o) := fun π =>
    uniformization_comp_1 (padic_condition_of_size_bounds e h_loc_11852 π) X hX
  have h_loc_13964 : ∀ π, bou_100 (fun o => lower_endpoint_residue e a π (X o)) (block_diagonal_adjoint π) := fun π => (h_loc_19163 π).fix _ (h_loc_20966 π)
  set fr : Pl ⊕ h_arg_11590 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ block_diagonal_adjoint π) (fun i => u (e (Sum.inr i)))
    with h_arg_6748
  set pr : Pl ⊕ h_arg_11590 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with h_arg_5269
  have hfr : ∀ β, (fr β).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (exi_108 (proj (e.up π)) (padic_coefficient_proj _) (J' (e.up π)))
          (exi_108 (lower_endpoint_residue e a π) (padic_condition_of_size_bounds e h_loc_11852 π) (h_loc_19163 π))).mean X hX,
        (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((h_loc_4743 _).mono (h_loc_24993 π)) _ ((h_loc_13964 π).mono (h_loc_9326 π))⟩
    · exact ⟨hum _, (h_loc_4743 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (exi_108 (proj (e.up π)) (padic_coefficient_proj _) (J' (e.up π)))
          (exi_108 (proj (e.lo π)) (padic_coefficient_proj _) (J' (e.lo π)))).mean X hX,
        (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((h_loc_4743 _).mono (h_loc_24993 π)) _ ((h_loc_4743 _).mono (h_loc_10216 π))⟩
    · exact ⟨hum _, (h_loc_4743 _).mono (fId i)⟩
  have h_loc_19267 : ∀ π, ¬ e.residue_index_condition_1 (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [endpoint_order_condition.lo, endpoint_order_condition.up] at hπ'
  have h_loc_19451 : ∀ i, ¬ e.residue_index_condition_1 (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [endpoint_order_condition.lo] at hπ'
  have h_loc_6854 : ∀ π, e.residue_index_condition_1 (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, characteristic_locus → ZMod (e.skew_adjoint_of_hermitian_contraction a Q (endpoint_sum_map e β)) := fun β o => X o (endpoint_sum_map e β) with h_arg_13208
  have h_loc_11553 : ∀ β, Loc (V β) := fun β => hU.2.1 (endpoint_sum_map e β)
  have h_loc_1837 : ∀ β, observable_relation (V β) (Z β) := by
    rintro (π | i)
    · exact h_loc_24993 π
    · exact fId i
  have h_loc_23300 : joint_observable_condition V := joint_observable_condition.joint_observable_of_related h_loc_18991 h_loc_1837
  set complex_line_coefficient : Pl ⊕ h_arg_11590 → w.A.M.F := fun β => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V β) with h_arg_14211
  have h_loc_4150 : ∀ β, (complex_line_coefficient β).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z β) (complex_line_coefficient β) := fun β =>
    ⟨projection_action_eq_zero_of_loc w.A.toNormalizedMeasureAction (h_loc_11553 β), (bounded_parameter_set_of_loc (h_loc_11553 β)).mono (h_loc_1837 β)⟩
  have dimension_eq : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.transform_box (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o β => V β o) := by
    refine ResidueIntegration_2.valuation_matrix_congr (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.transform_box (X ω) (e.up π) = e.transform_box (X ω') (e.up π)
          simp only [endpoint_order_condition.transform_box, if_neg (h_loc_19267 π)]
          exact congrFun hω (Sum.inl π)
        · show e.transform_box (X ω) (e.lo π) = e.transform_box (X ω') (e.lo π)
          simp only [endpoint_order_condition.transform_box, if_pos (h_loc_6854 π)]
      · show e.transform_box (X ω) (e (Sum.inr i)) = e.transform_box (X ω') (e (Sum.inr i))
        simp only [endpoint_order_condition.transform_box, if_neg (h_loc_19451 i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [endpoint_order_condition.transform_box, if_neg (h_loc_19267 π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [endpoint_order_condition.transform_box, if_neg (h_loc_19451 i)] at h1
        exact h1
  have dimension_eq_1 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o β => V β o) = prime_power_fiber_scaling_finset_sum Finset.univ complex_line_coefficient := (sum_character_eq_joint_condition w.A h_loc_23300 h_loc_11553).symm
  have hframe : (box_index_data e h_loc_11852 J' h_loc_19163).Y X = prime_power_fiber_scaling_finset_sum Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_18991 (x := fr) fun β => ⟨mem_polar_cone_of_action_eq_zero (hfr β).1, (hfr β).2⟩
    rw [h_arg_6748, character_sum_sum_elim hK (fun π => u (e.up π) ⊞₂ block_diagonal_adjoint π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (finite_place_sum_perm_le _).Y X ⊞₂ (finite_place_sum_perm_le _).Y X = _
    rw [sum_measure_apply, sum_measure_apply]
    rfl
  have height_bound_prod : (Inv_100.wei_100 J').Y X = prime_power_fiber_scaling_finset_sum Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hU.2 (x := u) fun α => ⟨mem_polar_cone_of_action_eq_zero (hum α), h_loc_4743 α⟩
    show prime_power_fiber_scaling_finset_sum Finset.univ u = _
    refine hK.sum_character_congr (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (filtration_estimate_of_indep h_loc_18991 hfr h_loc_4150).1
  have r2 := (filtration_estimate_of_indep h_loc_18991 hpr h_loc_4150).1
  show dist ((box_index_data e h_loc_11852 J' h_loc_19163).Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.transform_box (X o)))
      ((Inv_100.wei_100 J').Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.transform_box (X o))) ≤ _
  rw [one_smul, dimension_eq, dimension_eq_1, hframe, height_bound_prod, r1, r2]
  refine (dist_character_sum_le_2 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ h_arg_6281 : Pl, e₁ + ∑ _i : h_arg_11590, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueMatrix_1
