module
public import P.ExistsUniformBallExponent_M02168
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.ParameterCornerBound_M07574
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section Origin

variable {w : com_125.FlatUltrafilterModel}

private lemma local_test_eq_dist_zero (p : w.A.M.F) : isi_100 p = dist p 0 := by
  rw [← dist_add_right_1 (0 : w.A.M.F) p, zero_box_add_1, dist_comm]

private lemma entropy_empty_projection : H (fin_110 (∅ : Finset prime_measure_index)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset prime_measure_index)) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      (thi_100 fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = 1 := by
    intro c
    have : (fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [thi_100]
  simp [hs]

private lemma bounded_parameter_zero_3 {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.A.M.F) := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z

private lemma local_mean_size_zero (θ : ℝ≥0) : isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)) = 0 := by
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)).Is (fin_110 (∅ : Finset prime_measure_index)) := by
    rw [FiniteMeasureModels.is_iff_ker_eq]
    ext a b
    unfold Ari_102.exists_integral_tuple_of_valuation_bound
    exact Iff.rfl
  rw [signed_indicator_eq_and_abs hB (bounded_parameter_zero_3 _) θ]
  have hneg : isi_100 (finite_coordinate_element w.A.toNormalizedMeasureAction (∅ : Finset prime_measure_index)) = 0 := by
    have h2 := (finite_coordinate_integrable_and_norm_sq (W := w.A.toNormalizedMeasureAction) (∅ : Finset prime_measure_index)).2
    rw [entropy_empty_projection] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)) = finite_coordinate_element w.A.toNormalizedMeasureAction ∅ := by
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]
  refine le_antisymm ?_ (matrix_norm_nonneg _)
  calc isi_100 (filtration_level_condition_bounded_filtration_map (fin_110 ∅) (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices ∅)))
      ≤ isi_100 (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) := Lift.parameter_corner_bound _ _
    _ ≤ isi_100 (0 : w.A.M.F) + isi_100 (θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) :=
        Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_weighted_bound _ _
    _ = 0 := by rw [prime_local_map_zero, gauss_valuation_smul, hB', hneg]; simp

private lemma filtration_level_zero (R : ℝ) (hR : 0 ≤ R) : filtration_level_condition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Mri_100.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Mri_100.zero_step, show ¬ a ≤ 0 by intro h; linarith]

private lemma standard_lattice_point_condition : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma siegel_family_ext {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma smul_invariant_fiber_family {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : marked_geometric_fiber)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : Inv_100.smul c (invariant_family_of_fiber (w := w) 0 v T) = FiniteIndexData.exists_bounded_local_ideal_expansion := by
  apply siegel_family_ext
  funext X
  show c • weighted_character (w := w) v T X = 0
  simp [weighted_character, prime_power_fiber_scaling_finset_sum]

end Origin

section BoundaryClosedFlags

variable {w : com_125.FlatUltrafilterModel} {κ MonotoneOrbitBounds : ℕ} [NeZero MonotoneOrbitBounds] {ϖ : ℝ≥0} {R : ℕ}

private lemma orbit_uniformization_dist_bound (hϖ : 0 < ϖ) (X : characteristic_locus → EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) (hX : siegel_uniformization_1 X) :
    dist ((SurjectiveParabolicLieEndomorphism (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (invariant_family_of_fiber (w := w) 0 (marked_fiber_triple i) (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))) =
      fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)) :=
    funext fun i => smul_invariant_fiber_family _ _ _
  have h2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R
      fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))) FiniteIndexData.exists_bounded_local_ideal_expansion (2 * 0 + 22 / ϖ) := by
    refine FiniteIndexData.constant_square_corner_bounds zero_one_two_injective standard_lattice_point_condition (by norm_num) hϖ FiniteIndexData.exists_bounded_local_ideal_expansion (fun Y hY => ?_)
    exact ⟨0, filtration_level_zero _ (by positivity), by simp [FiniteIndexData.exists_bounded_local_ideal_expansion]⟩
  have e2 := h2 X hX
  have hz : (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (invariant_family_of_fiber (w := w) 0 (marked_fiber_triple i) (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))).Y X) 0 ≤ _
  rw [hl, ← local_test_eq_dist_zero, gauss_valuation_smul, local_test_eq_dist_zero]
  have spe_100 : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [spe_100]
  push_cast
  linarith

private lemma square_corner_parabolic_bound (hϖ : 0 < ϖ) :
    FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R) FiniteIndexData.exists_bounded_local_ideal_expansion (66 / ϖ) :=
  fun X hX => orbit_uniformization_dist_bound hϖ X hX

private lemma lattice_span_distance_bound (hϖ : 0 < ϖ) (X : characteristic_locus → EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) (hX : siegel_uniformization_1 X) :
    dist ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X)
      ((FiniteIndexData.global_bound_of_projective_image (5 * ((0 : ℕ) : ℝ≥0)) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))).Y X) ≤
      66 / ϖ :=
    FiniteIndexData.SquareCornerBounds.global_bound_of_projective_image _ (square_corner_parabolic_bound hϖ) X hX
  have h0 : dist ((FiniteIndexData.global_bound_of_projective_image (5 * ((0 : ℕ) : ℝ≥0))
      (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))).Y X) 0 = 0 := by
    show dist (mat_100 w.A.toNormalizedMeasureAction _ 0) 0 = 0
    rw [← local_test_eq_dist_zero]
    exact local_mean_size_zero _
  have h3 := dist_triangle ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X)
    ((FiniteIndexData.global_bound_of_projective_image (5 * ((0 : ℕ) : ℝ≥0)) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma twist_bijective {N₁ : ℕ} (D : NormalizedWeightCoordinates κ 0 → ZMod N₁) :
    Function.Bijective fun a : EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds => twist_equivariant_map a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod MonotoneOrbitBounds)), fun a => ?_, fun b => ?_⟩
  · simp [twist_equivariant_map, combine_residue_families_1]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod MonotoneOrbitBounds) + ((D α).val : ZMod MonotoneOrbitBounds) = b.2 α
    ring

private lemma twist_pair_map {N₁ : ℕ} [NeZero N₁] :
    padic_coefficient_condition fun p : EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds × (NormalizedWeightCoordinates κ 0 → ZMod N₁) => twist_equivariant_map p.1 p.2 := by
  intro c
  have e : {p : EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds × (NormalizedWeightCoordinates κ 0 → ZMod N₁) // twist_equivariant_map p.1 p.2 = c} ≃
      (NormalizedWeightCoordinates κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod MonotoneOrbitBounds)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod MonotoneOrbitBounds) + ((d α).val : ZMod MonotoneOrbitBounds) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [twist_equivariant_map, combine_residue_families_1]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end BoundaryClosedFlags

theorem square_corner_parabolic_of_large_error {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {κ MonotoneOrbitBounds N₁ : ℕ} [NeZero MonotoneOrbitBounds] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl linear_approximation_filter : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R)
        (FiniteIndexData.square_corner_bounds_map (5 * ((0 : ℕ) : ℝ≥0)) id (lattice_span_locus_mono ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R)) o ∧
    ∀ ζ : ∀ α : NormalizedWeightCoordinates κ 0, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α),
      Le (twist_equivariant_map (𝓔 := ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ))) (N₁ := N₁)) (lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R)
        (Inv_100.smul (5 * ((0 : ℕ) : ℝ≥0)) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have h_loc_18137 : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have h_loc_4033 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => twist_bijective D, fun A X h_le_5470 => ?_⟩⟩
  · show dist ((SurjectiveParabolicLieEndomorphism (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X)
      ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤ o
    rw [h5, MetricCone.nnreal_zero_smul, box_zero_eq_top]
    have h1 := orbit_uniformization_dist_bound (w := w) (R := R) hϖ X hX
    have h2 := lattice_span_distance_bound (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((SurjectiveParabolicLieEndomorphism (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X) 0
      ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_loc_18137] at h1 h2
    rw [h_loc_4033] at ho
    linarith
  · have hy : ∀ Z, (Inv_100.smul (5 * ((0 : ℕ) : ℝ≥0)) (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, MetricCone.nnreal_zero_smul]
    rw [hy, box_zero_eq_top, box_zero_eq_top]
    have hA : siegel_uniformization_1 A := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ h_le_5470
    have hA' : siegel_uniformization_1 fun o => twist_equivariant_map (A o) (X o) :=
      FiniteIndexData.uniformization_comp_1 (f := fun p : EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds × (NormalizedWeightCoordinates κ 0 → ZMod N₁) =>
        twist_equivariant_map p.1 p.2) twist_pair_map _ h_le_5470
    have h1 := lattice_span_distance_bound (w := w) (R := R) hϖ A hA
    have h2 := lattice_span_distance_bound (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y A) 0
      ((lattice_span_locus_mono (w := w) ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds ϖ R).Y fun o => twist_equivariant_map (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_loc_18137] at h1 h2
    rw [h_loc_4033] at ho
    linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1

