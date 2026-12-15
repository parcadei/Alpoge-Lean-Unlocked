module

public import P.RationalMatrixAlgebraConditions_M09698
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

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

section Helpers

variable {w : com_125.FlatUltrafilterModel}

private lemma local_size_eq_dist_zero (p : w.A.M.F) : isi_100 p = dist p 0 := by
  rw [← dist_add_right_1 (0 : w.A.M.F) p, zero_box_add_1, dist_comm]

private lemma entropy_empty_projection_1 : H (fin_110 (∅ : Finset prime_measure_index)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset prime_measure_index)) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      (thi_100 fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = 1 := by
    intro c
    have : (fun ω => fin_110 (∅ : Finset prime_measure_index) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [thi_100]
  simp [hs]

private lemma bounded_parameter_set_zero_1 {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.A.M.F) := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z

private lemma local_mean_zero_1 (θ : ℝ≥0) : isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)) = 0 := by
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)).Is (fin_110 (∅ : Finset prime_measure_index)) := by
    rw [FiniteMeasureModels.is_iff_ker_eq]
    ext a b
    unfold Ari_102.exists_integral_tuple_of_valuation_bound
    exact Iff.rfl
  rw [signed_indicator_eq_and_abs hB (bounded_parameter_set_zero_1 _) θ]
  have hneg : isi_100 (finite_coordinate_element w.A.toNormalizedMeasureAction (∅ : Finset prime_measure_index)) = 0 := by
    have h2 := (finite_coordinate_integrable_and_norm_sq (W := w.A.toNormalizedMeasureAction) (∅ : Finset prime_measure_index)).2
    rw [entropy_empty_projection_1] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index)) = finite_coordinate_element w.A.toNormalizedMeasureAction ∅ := by
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]
  refine le_antisymm ?_ (matrix_norm_nonneg _)
  calc isi_100 (filtration_level_condition_bounded_filtration_map (fin_110 ∅) (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices ∅)))
      ≤ isi_100 (0 ⊞₂ θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) := Lift.parameter_corner_bound _ _
    _ ≤ isi_100 (0 : w.A.M.F) + isi_100 (θ • FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction (FilteredNilpotentGenerators.extract_weighted_indices (∅ : Finset prime_measure_index))) :=
        Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_weighted_bound _ _
    _ = 0 := by rw [prime_local_map_zero, gauss_valuation_smul, hB', hneg]; simp

private lemma local_transform_norm_le (θ : ℝ≥0) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {u : w.A.M.F} (hu : bou_100 Z u) :
    isi_100 (mat_100 w.A.toNormalizedMeasureAction θ u) ≤ isi_100 u := by
  have h1 := dist_local_mean_le (W := w.A.toNormalizedMeasureAction) (hu.parameter_condition_of_local int_109) ((bounded_parameter_set_zero_1 (w := w) Z).parameter_condition_of_local int_109) θ
  have h2 := dist_triangle (mat_100 w.A.toNormalizedMeasureAction θ u) (mat_100 w.A.toNormalizedMeasureAction θ 0) 0
  rw [local_size_eq_dist_zero, local_size_eq_dist_zero]
  rw [← local_size_eq_dist_zero (mat_100 w.A.toNormalizedMeasureAction θ 0), local_mean_zero_1] at h2
  rw [← local_size_eq_dist_zero u] at h1 ⊢
  linarith

private lemma zero_mem_filtration (R : ℝ) (hR : 0 ≤ R) : filtration_level_condition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Mri_100.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Mri_100.zero_step, show ¬ a ≤ 0 by intro h; linarith]

private lemma standard_triple_lattice_point_1 : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma finset_sum_character_zero_2 {σ : Type} (s : Finset σ) : prime_power_fiber_scaling_finset_sum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, zero_box_add_1]

private lemma size_sum_le_sum_size {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  have h := dist_finset_sum_le_sum_dist_1 s u (fun _ => (0 : w.A.M.F))
  rw [finset_sum_character_zero_2] at h
  rw [local_size_eq_dist_zero]
  simpa [← local_size_eq_dist_zero] using h

private lemma siegel_family_average_norm_le {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : marked_geometric_fiber → Inv_100 w Γ)
    {F : ℝ} (hz : ∀ v (X : characteristic_locus → Γ), siegel_uniformization_1 X → isi_100 ((z v).Y X) ≤ F) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((siegel_family_average ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i)))
      (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => FiniteIndexData.exists_bounded_local_ideal_expansion) (4 * F + 2 / ϖ) := by
    refine FiniteIndexData.SquareCornerBounds.has_100 zero_one_two_injective standard_triple_lattice_point_1 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (bounded_weighted_family_estimate (marked_fiber_triple i) • (z (marked_fiber_triple i)).Y Y) 0 ≤ 4 * F
    rw [← local_size_eq_dist_zero, gauss_valuation_smul]
    have hc : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [bounded_weighted_family_estimate, marked_fiber_triple] <;> norm_num
    have hF := hz (marked_fiber_triple i) Y hY
    have h0 := matrix_norm_nonneg ((z (marked_fiber_triple i)).Y Y)
    nlinarith [NNReal.coe_nonneg (bounded_weighted_family_estimate (marked_fiber_triple i))]
  have h2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ)) FiniteIndexData.exists_bounded_local_ideal_expansion
      (2 * 0 + 22 / ϖ) := by
    refine FiniteIndexData.constant_square_corner_bounds zero_one_two_injective standard_triple_lattice_point_1 (by norm_num) hϖ FiniteIndexData.exists_bounded_local_ideal_expansion (fun Y hY => ?_)
    exact ⟨0, zero_mem_filtration _ (by positivity), by simp [FiniteIndexData.exists_bounded_local_ideal_expansion]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show isi_100 ((3 : ℝ≥0) • (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [gauss_valuation_smul, local_size_eq_dist_zero]
  have spe_100 := dist_triangle ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i))).Y X)
    ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y X) 0
  have : (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma loc_comp {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma fiber_family_integral {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((invariant_family_of_fiber (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) ≤ _
  refine (size_sum_le_sum_size _ _).trans ?_
  have hi : ∀ i, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := loc_comp hX.1 (fun x => restrict_initial_coordinates v i (T x))
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq hl]
    apply Real.sqrt_le_sqrt
    rw [← siegel_uniformization_1.H hX]
    exact entropy_le_of_observable hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma card_equivariant_domain_map_le {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (hinj : Function.Injective (domain_weight_vector 𝓔 N))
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

end Helpers

theorem exists_normalized_coordinate_constants : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) ∧ FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 exh_100 R hR1 h_le_389
  by_cases hX : ∃ X : characteristic_locus → EquivariantDomainMap 𝓔 N, siegel_uniformization_1 X
  · obtain ⟨X, h_loc_20584⟩ := hX
    rw [FiniteIndexData.siegel_value_eq_of_uniformization _ X h_loc_20584]
    refine ⟨matrix_norm_nonneg _, ?_⟩
    have hT := sc.hundred_le_thirtieth_power
    have hΘ := hS.hundred_le_theta
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.log_terms_le_fractional_powers.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h_loc_1377 : (40 : ℝ) ≤ ϖ := by
      rw [hS.radius_eq_scaled_exp]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
      nlinarith
    have h_lt_46 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have h_le_1469 : 1 ≤ κ := by
      rw [hS.kappa_eq_ceil_inv_sq]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hlo_118 : 0 ≤ valuation_range :=
      le_trans (abs_nonneg _) (h_loc_7091 (X (Classical.arbitrary characteristic_locus)) (⟨0, h_le_1469⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h_loc_5194 : Real.log (2 * valuation_range + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt valuation_range 1 with h1 | h1
      · have : Real.log (2 * valuation_range + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * valuation_range + 1) ≤ Real.log 3 + Real.log valuation_range := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have h_le_6895 : (0 : ℝ) < Fintype.card (EquivariantDomainMap 𝓔 N) := by
      have : Nonempty (EquivariantDomainMap 𝓔 N) := ⟨X (Classical.arbitrary characteristic_locus)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := card_equivariant_domain_map_le 𝓔 hinj h_loc_7091 hlo_118
      have h1 : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * valuation_range + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log h_le_6895 hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * valuation_range + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * valuation_range + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_loc_5194 h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 Y → isi_100 ((invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (fiber_family_integral v (domain_weight_vector 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := siegel_family_average_norm_le h_lt_46 R (fun v => invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) hF X h_loc_20584
    have h_loc_11894 : isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ≤ isi_100 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).Y X) :=
      local_transform_norm_le _ h_loc_20584.1 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).fix X h_loc_20584)
    have hb : isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have h_loc_19667 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : isi_100 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have h_loc_3391 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have ten_101 := hS.theta_pow_le_scale
    have adj_101 : 0 < sc.T := by linarith
    have h_le_3767 : 0 ≤ Θ := by linarith
    have hlo_102 : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) ten_101 (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [Real.rpow_neg adj_101.le]
    have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      positivity
    calc isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 :=
          mul_le_mul_of_nonneg_right hb h_loc_20242
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 := mul_le_mul_of_nonneg_right hlo_102 h_loc_20242
      _ = 1 := by rw [hlo_101, mul_inv_cancel₀ (by positivity)]
  · simp [FiniteIndexData.specialized_height_data, hX]

end ExtendedRiemannHypothesis_1.Filter
