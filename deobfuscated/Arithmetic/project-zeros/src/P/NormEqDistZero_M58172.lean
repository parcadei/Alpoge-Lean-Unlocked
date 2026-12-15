module

public import P.FiniteBallRegion_M22158
public import P.FilteredWeightApply_M38689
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

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals


variable {w : com_125.FlatUltrafilterModel}

theorem norm_eq_dist_zero (p : w.A.M.F) : isi_100 p = dist p 0 := by
  rw [← dist_add_right_1 (0 : w.A.M.F) p, zero_box_add_1, dist_comm]

theorem finite_projection_empty : H (fin_110 (∅ : Finset prime_measure_index)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset prime_measure_index)) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      (thi_100 fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = 1 := by
    intro c
    have : (fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [thi_100]
  simp [hs]

theorem bounded_parameter_zero {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.A.M.F) := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z

theorem local_mean_square_zero_1 (θ : ℝ≥0) : isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)) = 0 := by
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)).Is (fin_110 (∅ : Finset prime_measure_index)) := by
    rw [FiniteMeasureModels.is_iff_ker_eq]
    ext a b
    unfold Ari_102.exists_integral_tuple_of_valuation_bound
    exact Iff.rfl
  rw [signed_indicator_eq_and_abs hB (bounded_parameter_zero _) θ]
  have hneg : isi_100 (finite_coordinate_element w.A.toNormalizedMeasureAction (∅ : Finset prime_measure_index)) = 0 := by
    have h2 := (finite_coordinate_integrable_and_norm_sq (W := w.A.toNormalizedMeasureAction) (∅ : Finset prime_measure_index)).2
    rw [finite_projection_empty] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)) = finite_coordinate_element w.A.toNormalizedMeasureAction ∅ := by
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]
  refine le_antisymm ?_ (matrix_norm_nonneg _)
  calc isi_100 (filtration_level_condition_bounded_filtration_map (fin_110 ∅) (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices ∅)))
      ≤ isi_100 (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) := Lift.parameter_corner_bound _ _
    _ ≤ isi_100 (0 : w.A.M.F) + isi_100 (θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) :=
        Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_weighted_bound _ _
    _ = 0 := by rw [prime_local_map_zero, gauss_valuation_smul, hB', hneg]; simp

theorem local_mean_square_le (θ : ℝ≥0) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {u : w.A.M.F} (hu : bou_100 Z u) :
    isi_100 (mat_100 w.A.toNormalizedMeasureAction θ u) ≤ isi_100 u := by
  have h1 := dist_local_mean_le (W := w.A.toNormalizedMeasureAction) (hu.parameter_condition_of_local int_109) ((bounded_parameter_zero (w := w) Z).parameter_condition_of_local int_109) θ
  have h2 := dist_triangle (mat_100 w.A.toNormalizedMeasureAction θ u) (mat_100 w.A.toNormalizedMeasureAction θ 0) 0
  rw [norm_eq_dist_zero, norm_eq_dist_zero]
  rw [← norm_eq_dist_zero (mat_100 w.A.toNormalizedMeasureAction θ 0), local_mean_square_zero_1] at h2
  rw [← norm_eq_dist_zero u] at h1 ⊢
  linarith

theorem zero_mem_filtration_level (R : ℝ) (hR : 0 ≤ R) : filtration_level_condition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Mri_100.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Mri_100.zero_step, show ¬ a ≤ 0 by intro h; linarith]

theorem standard_triple_lattice_condition : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem sum_character_zero {σ : Type} (s : Finset σ) : prime_power_fiber_scaling_finset_sum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, zero_box_add_1]

theorem norm_sum_character_le {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  have h := dist_finset_sum_le_sum_dist_1 s u (fun _ => (0 : w.A.M.F))
  rw [sum_character_zero] at h
  rw [norm_eq_dist_zero]
  simpa [← norm_eq_dist_zero] using h
theorem siegel_average_integral_bound {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : marked_geometric_fiber → Inv_100 w Γ)
    {F : ℝ} (hz : ∀ v (X : characteristic_locus → Γ), siegel_uniformization_1 X → isi_100 ((z v).Y X) ≤ F) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((siegel_family_average ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i)))
      (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => FiniteIndexData.exists_bounded_local_ideal_expansion) (4 * F + 2 / ϖ) := by
    refine FiniteIndexData.SquareCornerBounds.has_100 zero_one_two_injective standard_triple_lattice_condition (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (bounded_weighted_family_estimate (marked_fiber_triple i) • (z (marked_fiber_triple i)).Y Y) 0 ≤ 4 * F
    rw [← norm_eq_dist_zero, gauss_valuation_smul]
    have hc : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [bounded_weighted_family_estimate, marked_fiber_triple] <;> norm_num
    have hF := hz (marked_fiber_triple i) Y hY
    have h0 := matrix_norm_nonneg ((z (marked_fiber_triple i)).Y Y)
    nlinarith [NNReal.coe_nonneg (bounded_weighted_family_estimate (marked_fiber_triple i))]
  have h2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ)) FiniteIndexData.exists_bounded_local_ideal_expansion
      (2 * 0 + 22 / ϖ) := by
    refine FiniteIndexData.constant_square_corner_bounds zero_one_two_injective standard_triple_lattice_condition (by norm_num) hϖ FiniteIndexData.exists_bounded_local_ideal_expansion (fun Y hY => ?_)
    exact ⟨0, zero_mem_filtration_level _ (by positivity), by simp [FiniteIndexData.exists_bounded_local_ideal_expansion]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show isi_100 ((3 : ℝ≥0) • (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [gauss_valuation_smul, norm_eq_dist_zero]
  have spe_100 := dist_triangle ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i))).Y X)
    ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y X) 0
  have : (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem loc_comp_1 {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem fiber_family_integrality {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((invariant_family_of_fiber (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) ≤ _
  refine (norm_sum_character_le _ _).trans ?_
  have hi : ∀ i, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := loc_comp_1 hX.1 (fun x => restrict_initial_coordinates v i (T x))
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq hl]
    apply Real.sqrt_le_sqrt
    rw [← siegel_uniformization_1.H hX]
    exact entropy_le_of_observable hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem card_equivariant_maps_le {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    {valuation_range : ℝ} (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (h0 : 0 ≤ valuation_range) :
    (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (2 * valuation_range + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊valuation_range⌋ with hM
  have hmem : ∀ x α, domain_weight_vector 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (h_loc_7091 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(domain_weight_vector 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨domain_weight_vector 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have first_period_eq : 0 ≤ M := Int.floor_nonneg.mpr h0
  have h_loc_3178 : (M : ℝ) ≤ valuation_range := Int.floor_le valuation_range
  have hcard : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
  rw [hcard] at hc
  calc (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * valuation_range + 1) ^ (κ * (m + 1)) := by
        have h_le_7479 : (0 : ℝ) ≤ M := by exact_mod_cast first_period_eq
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith


theorem ball_indicator_weight_le_one (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter m j : ℕ) (μ : ℝ) :
    Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1) j μ ≤ 1 := by
  unfold Cone.pri_103
  split_ifs
  · by_cases h : μ ∈ finite_ball_region g i₀ kl linear_approximation_filter
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem measurable_set_finite_ball (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : MeasurableSet (finite_ball_region g i₀ kl linear_approximation_filter) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc

theorem measurable_ball_indicator_weight (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter m j : ℕ) :
    Measurable (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1) j) := by
  unfold Cone.pri_103
  split_ifs
  · exact measurable_const.indicator (measurable_set_finite_ball g i₀ kl linear_approximation_filter)
  · exact measurable_const

theorem mem_ball_region_of_scale {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)) {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i) : μ ∈ finite_ball_region g i₀ kl linear_approximation_filter :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem ball_indicator_family_bound {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter : ℕ} (exists_compatible_local_transform : kl ≤ i₀) (m : ℕ) :
    (ResidueSetMeasure.truncate_ball_data g i₀ kl linear_approximation_filter).is_ball_bound (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + linear_approximation_filter := hi
    rw [ResidueSetMeasure.shifted_grid_interval_eq] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := mem_ball_region_of_scale hmem hμ
    have h2 := mem_ball_region_of_scale hmem hμ'
    unfold Cone.pri_103
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ finite_ball_region g i₀ kl linear_approximation_filter := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + linear_approximation_filter; omega)
      rw [ResidueSetMeasure.shifted_grid_interval_eq, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.pri_103
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem prime_projection_profile_comparison {g : FiniteSetWithZeroAndFinset} {m n i₀ kl linear_approximation_filter : ℕ} {ε : ℝ} (hmn : m ≤ n) (exists_compatible_local_transform : kl ≤ i₀)
    (hε : 0 < ε) (congruent_one_pow : ε ≤ 1 / 10) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊) (h_le_1483 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    profile_comparison n (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1))
      (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) ≤ m * ε⁻¹ := by
  have trace_bound_of_entry_bounds : profile_comparison n (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1))
      (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) =
      profile_comparison m (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1))
        (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) := by
    unfold profile_comparison
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.pri_103, hj']
  rw [trace_bound_of_entry_bounds]
  refine (profile_comparison_self_le_2 (ball_indicator_family_bound exists_compatible_local_transform m) (ball_indicator_weight_le_one g i₀ kl linear_approximation_filter m)
    (measurable_ball_indicator_weight g i₀ kl linear_approximation_filter m)).trans ?_
  have hη := g.inv_sq_pos
  have hlo_200 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have h_loc_13060 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have level_ne_one : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have exc_100 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [h_le_1483]
    exact Nat.ceil_lt_add_one (div_nonneg hlo_200 hη.le)
  have nor_101 : (linear_approximation_filter : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_loc_10353]
    exact Nat.ceil_lt_add_one (div_nonneg h_le_6659 hη.le)
  have h_le_3447 := g.scale_eq_4
  have hK : ((ResidueSetMeasure.truncate_ball_data g i₀ kl linear_approximation_filter).K : ℝ) * (ResidueSetMeasure.truncate_ball_data g i₀ kl linear_approximation_filter).η ≤ ε⁻¹ := by
    show ((kl + linear_approximation_filter : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_5
