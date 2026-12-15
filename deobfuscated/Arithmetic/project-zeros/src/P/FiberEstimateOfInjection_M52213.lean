module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.DisjointIndicesInjectiveReindex_M94651
public import P.ExistsUniformTraceBound_M30734
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.ObservableRelationPrimePowerZeroOne_M31879
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.ExistsLipschitzRemainder_M12605
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_7

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem fiber_estimate_of_injection {w : com_125.FlatUltrafilterModel} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : Inv_100 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (Inv_100.differential_height_data_of_coordinates_2 θ) y δ) {I : Finset prime_measure_index} (E : characteristic_locus → Γ)
    (hE : siegel_uniformization_1 E) (h_loc_16511 : (FilteredNilpotentGenerators.extract_weighted_indices I).Is E) :
    dist (y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I)
      (filtration_level_condition_bounded_filtration_map E (y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, h_loc_16765⟩ := finsupp_dual_coordinate_relation G I
  have h_loc_19012 : DependsOn E (I : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_loc_16511
  have h_loc_19062 : DependsOn A (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_loc_16765
  have h_loc_3274 : siegel_uniformization_1 (exi_114 E A) := uniform_pair_iff.2 ⟨hE, hA, indep_of_disjoint_supports h_loc_19012 h_loc_19062 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have h_loc_11679 : siegel_uniformization_1 (f ∘ exi_114 E A) := PrimeIndexedMeasures.uniform_comp_bijective h_loc_3274 hf
  have h_linIndep_45 : DependsOn (exi_114 E A) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
    intro x x' hxx
    have h1 : E x = E x' := h_loc_19012 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := h_loc_19062 fun i hi => hxx i (by simp [hi])
    simp [exi_114, h1, h2]
  have h_loc_1795 : DependsOn (f ∘ exi_114 E A) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [h_linIndep_45 hxx]
  obtain ⟨ς, h_arg_11528, h_arg_10559⟩ := conj h_linIndep_45 h_loc_1795 (FiniteMeasureModels.uniformizations_equivalent h_loc_3274 h_loc_11679)
  have h_loc_21152 : prime_power_lift_condition_reindex ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun h_arg_10559 ω)
  have h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun h_arg_10559 ω)
  have h_loc_3018 : siegel_uniformization_1 (fun o => (A o, E o)) :=
    uniform_pair_iff.2 ⟨hA, hE, indep_of_disjoint_supports h_loc_19062 h_loc_19012 hIJ.symm⟩
  have h_loc_16413 := h.2 A E h_loc_3018
  have wed_100 : ς • ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E) =
      (Inv_100.differential_height_data_of_coordinates_2 θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [smul_box_add, (Inv_100.differential_height_data_of_coordinates_2 θ).eqv ς A hA, y.eqv ς E hE, h_loc_21152, h_loc_19272]
  have hdist : dist (ς • ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E)) ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [wed_100, dist_comm]
    exact h_loc_16413
  have h_loc_8275 : supported_on_variables I (y.Y E) := bou_100.supported_on_of_depends_on (y.fix E hE) h_loc_19012
  have h_loc_4846 : bou_100 A (witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) := by
    have := (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := G) 1).fix A hA
    simpa [Inv_100.differential_height_data_of_coordinates_2] using this
  have h_loc_1165 : (FilteredNilpotentGenerators.extract_weighted_indices (I ∪ J)).power_series_evaluation_condition (y.Y E) := by
    show supported_on_variables (I ∪ J) ((1 : residue_coordinate_space)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact h_loc_8275.mono Finset.subset_union_left
  have h_loc_3402 : (FilteredNilpotentGenerators.extract_weighted_indices (I ∪ J)).power_series_evaluation_condition (witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) := by
    show supported_on_variables (I ∪ J) ((1 : residue_coordinate_space)⁻¹ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A)
    rw [inv_one, one_smul]
    exact (bou_100.supported_on_of_depends_on h_loc_4846 h_loc_19062).mono Finset.subset_union_right
  have hneg : finite_coordinate_element w.A.toNormalizedMeasureAction I = witt_lift_matrix_condition w.A.toNormalizedMeasureAction A ⊞₂ finite_coordinate_element w.A.toNormalizedMeasureAction (I ∪ J) :=
    PrimeIndexedMeasures.GeneralPosition_1.finite_coordinate_union_eq ⟨hA, h_loc_16765⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I =
      ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E) ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction (I ∪ J) := by
    have key := PrimeIndexedMeasures.scaled_add_assoc h_loc_1165 h_loc_3402 θ
    simp only [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices, one_smul] at key
    rw [hneg, key, binary_sum_comm (y.Y E)]
    rfl
  have homogeneous_component_mem_move : dist (ς • (y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I)) (y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I) ≤ δ := by
    rw [hu0, smul_box_add, smul_comm ς θ, FiniteWeights_1.renaming_smul_coordinate h_arg_11528]
    calc _ ≤ dist (ς • ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E)) ((Inv_100.differential_height_data_of_coordinates_2 θ).Y A ⊞₂ y.Y E) +
          dist (θ • finite_coordinate_element w.A.toNormalizedMeasureAction (I ∪ J)) (θ • finite_coordinate_element w.A.toNormalizedMeasureAction (I ∪ J)) := dist_translate_scaled_sum _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have h_loc_9472 : supported_on_variables I (y.Y E ⊞₂ θ • finite_coordinate_element w.A.toNormalizedMeasureAction I) :=
    (supported_box_cone_and_closed I).1.box _ h_loc_8275 _ ((supported_box_cone_and_closed I).1.smul θ _ (FiniteWeights_1.supported_on_finite_coordinates I))
  exact FiniteIndexData.disjoint_index_independence hIJ h_loc_16511 hA h_loc_19062 hι h_arg_11528 h_loc_21152 h_loc_19272 h_loc_9472 homogeneous_component_mem_move

theorem embedded_family_estimate {w : com_125.FlatUltrafilterModel} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : Inv_100 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (Inv_100.differential_height_data_of_coordinates_2 θ) y δ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    ∃ B : FilteredNilpotentGenerators, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) (filtration_level_condition_bounded_filtration_map X (y.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := PrimeAverages.exists_filtered_generators hX
  obtain ⟨E, I, -, hE, h_loc_16511⟩ := finsupp_dual_coordinate_relation Γ (∅ : Finset prime_measure_index)
  obtain ⟨g, h_le_6348, -⟩ := FiniteMeasureModels.exists_orbit_reindex hB₀ h_loc_16511 hX hE
  subst h_le_6348
  refine ⟨FilteredNilpotentGenerators.move g (FilteredNilpotentGenerators.extract_weighted_indices I), FiniteMeasureModels.moved_realization h_loc_16511 g, ?_⟩
  have hneg : (FilteredNilpotentGenerators.move g (FilteredNilpotentGenerators.extract_weighted_indices I)).exi_106 w.A.toNormalizedMeasureAction = g • finite_coordinate_element w.A.toNormalizedMeasureAction I := by
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← smul_box_add, ← smul_bounded_filtration_map, _root_.dist_smul]
  exact fiber_estimate_of_injection hι h E hE h_loc_16511

end ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_7
