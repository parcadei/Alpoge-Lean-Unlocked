module

public import P.ExistsAuxiliaryPolynomialDegreeBound_M61085
public import P.IndependentWittCoordinateEstimate_M15290
public import P.ConstantRadiusFamilyEstimate_M39815
public import P.TraceObservableEquivalence_M90421
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.FinsetSumCharacterCongr_M50030
public import P.FinitePolynomialSystemEstimate_M26091
public import P.BoundedParameterSetOfLoc_M68071
public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone Had_100 Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem scalar_step_statistic_bounded (hξ : local_index_and_sum_pullback S U lam m ξ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) (a) :
    bou_100 (fun ω α => Z α ω) (ξ Z (scalar_step_matrix r x) a) := by
  intro g hg
  rw [hξ.2.modular_action_equivariance Z (scalar_step_matrix r x) _ g int_109
    (ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by rw [det_elementary_matrix_1]; exact isUnit_one))]
  have e : (fun α => prime_power_lift_condition_reindex g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem filtered_generator_coefficient_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) (B : FilteredNilpotentGenerators) {i : Fin (r + 1)}
    (height_bihomogeneous_le : ∀ l, l ≠ i → c l = 0) :
    -sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) ≤ matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) (B.exi_106 W) := by
  classical
  set F : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with h_loc_13165
  set f := ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) with h_arg_5757
  have hfix : bou_100 F f := scalar_step_statistic_bounded S hξ int_109 x _
  obtain ⟨K, hK⟩ := int_109.1.prime_power_lift_condition_reindex B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := PrimeIndexedMeasures.adjoint_spectral_condition_of_disjoint B.g hd
  have hneg : B.exi_106 W = (⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W :=
    (hsplit.level_seven_fiber_relations (W := W)).2.2
  have step₁ : matrix_family_bilinear_form f ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) +
      matrix_family_bilinear_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W) ≤ matrix_family_bilinear_form f (B.exi_106 W) := by
    rw [hneg]
    exact pairing_box_add_of_opposite _ _ _
  have hloc : Loc (prime_power_lift_condition_reindex B.g (fin_110 (K \ B.I))) := (loc_finite_coordinate_projection _).prime_power_lift_condition_reindex B.g
  have h_loc_6181 : admissible_parameter ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) := by
    rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, smul_local_observable B.g (loc_finite_coordinate_projection _)]
    exact (bounded_parameter_set_of_loc hloc).parameter_condition_of_local hloc
  have step₂ : 0 ≤ matrix_family_bilinear_form f ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) := by
    have h := PrimeBlockWeights.residue_assignment_transpose S hU hUI ok hξ hc x
    exact bilinear_form_nonneg_of_equivariant h.1 h.2 int_109 h_loc_6181
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).Is (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (FilteredNilpotentGenerators.extract_weighted_indices (B.I ∪ (K \ B.I))).Is (fin_110 (B.I ∪ (K \ B.I))) :=
      FiniteMeasureModels.is_iff_ker_eq.2 (ker_finite_coordinate_projection _)
    simpa [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices] using FiniteMeasureModels.moved_realization h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : characteristic_locus, fin_110 (B.I ∪ (K \ B.I)) ν = fin_110 (B.I ∪ (K \ B.I)) ν' →
      prime_power_lift_condition_reindex B.g⁻¹ F ν = prime_power_lift_condition_reindex B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_loc_8899 : fin_110 K ν = fin_110 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_extension_projection hK ν, ← apply_extension_projection hK ν', h_loc_8899]
  have h_loc_22432 : observable_relation F (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = prime_power_lift_condition_reindex B.g (prime_power_lift_condition_reindex B.g⁻¹ F) ω := by rw [reindex_inv_cancel]
      _ = prime_power_lift_condition_reindex B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = prime_power_lift_condition_reindex B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = prime_power_lift_condition_reindex B.g (prime_power_lift_condition_reindex B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [reindex_inv_cancel]
  have h_mem_1067 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).power_series_evaluation_condition f := (hfix.mono h_loc_22432).on hIs.ge
  have h_le_3935 : matrix_family_bilinear_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).top W) +
      matrix_family_bilinear_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W) = 0 :=
    ((FilteredNilpotentGenerators.adj_100 (W := W) _).filtration_split_iff _).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series h_mem_1067)
  have h_le_452 : siegel_uniformization_1 (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := (finite_projection_uniformization _).prime_power_lift_condition_reindex B.g
  have h_loc_19832 : matrix_family_bilinear_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).top W) ≤ sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := by
    rw [hIs.top, matrix_family_pairing_comm]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := com_125.Cone.trace_observable_equivalence h_le_452 int_109 h_loc_22432
    rw [valuation_matrix_eq_of_same_fibers h₂ h₁]
    exact PrimeIndexBounds.independent_witt_coordinate_estimate S hU hUI ok hξ hc int_109 x hind height_bihomogeneous_le
  linarith

def restrict_weights (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem coefficient_level_restrict_weights {n : ℕ} (hc : coefficient_level_condition n c) (s : Finset (Fin (r + 1))) : coefficient_level_condition n (restrict_weights s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [restrict_weights, h] using hc.1 l hab
    · simp [restrict_weights, h]
  · by_cases h : l ∈ s <;> simp [restrict_weights, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem restricted_relation_insert {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    exi_102 n (restrict_weights (insert j s) c) = exi_102 n (restrict_weights {j} c) + exi_102 n (restrict_weights s c) := by
  funext q
  simp only [exi_102, restrict_weights, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem paired_integrals_zero_1 {n : ℕ} : com_125.Cone.paired_integrals_eq_diagonal p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold com_125.Cone.paired_integrals_eq_diagonal
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : com_125.mat_100 p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [com_125.mat_100]
  rw [h]
  simp [prime_profile_value]

omit [NeZero p] [W.IsDense] in
theorem sign_weight_insert {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    sign_weight p n (eq_zero_of_forall_lie_eq_zero (restrict_weights (insert j s) c) U) = sign_weight p n (eq_zero_of_forall_lie_eq_zero (restrict_weights {j} c) U) + sign_weight p n (eq_zero_of_forall_lie_eq_zero (restrict_weights s c) U) := by
  unfold sign_weight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : eq_zero_of_forall_lie_eq_zero (restrict_weights s c) U l = 0 := by
      funext k μ
      simp [eq_zero_of_forall_lie_eq_zero, restrict_weights, hj]
    have z₂ : eq_zero_of_forall_lie_eq_zero (restrict_weights (insert l s) c) U l = eq_zero_of_forall_lie_eq_zero (restrict_weights {l} c) U l := by
      funext k μ
      simp [eq_zero_of_forall_lie_eq_zero, restrict_weights]
    rw [z₁, z₂, paired_integrals_zero_1, add_zero]
  · have z₁ : eq_zero_of_forall_lie_eq_zero (restrict_weights {j} c) U l = 0 := by
      funext k μ
      simp [eq_zero_of_forall_lie_eq_zero, restrict_weights, h1]
    have z₂ : eq_zero_of_forall_lie_eq_zero (restrict_weights (insert j s) c) U l = eq_zero_of_forall_lie_eq_zero (restrict_weights s c) U l := by
      funext k μ
      simp [eq_zero_of_forall_lie_eq_zero, restrict_weights, h1]
    rw [z₁, z₂, paired_integrals_zero_1, zero_add]

theorem neg_sign_weight_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) (B : FilteredNilpotentGenerators) :
    -sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) ≤ matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) (B.exi_106 W) := by
  have hframe : IntegralDifferentialBasis (scalar_step_matrix r x) :=
    ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by rw [det_elementary_matrix_1]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero (restrict_weights s c) U) ≤
      matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights s c))) (B.exi_106 W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact filtered_generator_coefficient_bound S hU hUI ok hξ (coefficient_level_restrict_weights hc ∅) int_109 x B (i := 0) fun l _ => by
        funext k
        simp [restrict_weights]
    | insert j s hj ih =>
      have h1 := filtered_generator_coefficient_bound S hU hUI ok hξ (coefficient_level_restrict_weights hc {j}) int_109 x B (i := j) fun l hl => by
        funext k
        simp [restrict_weights, hl]
      have h2 := pairing_box_add_of_opposite (B.exi_106 W) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights {j} c)))
        (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights s c)))
      rw [matrix_family_pairing_comm (B.exi_106 W), matrix_family_pairing_comm (B.exi_106 W), matrix_family_pairing_comm (B.exi_106 W)] at h2
      have log_height_add_le_of_finrank_le : ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights {j} c) + exi_102 (m + 1) (restrict_weights s c)) =
          ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights {j} c)) ⊞₂ ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights s c)) :=
        hξ.2.add Z (scalar_step_matrix r x) (exi_102 (m + 1) (restrict_weights {j} c)) (exi_102 (m + 1) (restrict_weights s c)) int_109 hframe
      rw [restricted_relation_insert hj, sign_weight_insert hj, log_height_add_le_of_finrank_le]
      linarith
  have e : restrict_weights Finset.univ c = c := by
    funext l k
    simp [restrict_weights]
  simpa [e] using key Finset.univ

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution
