module

public import P.PrimeMeasureEstimateOfLargePrime_M69444
public import P.ProjectiveResidueClass_M50558
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.ExistsBoundedProjectiveScaling_M83858
import P.ConeOfNonnegativeFamily_M90789
import P.UniformizationRowSum_M01645
import P.NonnegativeFamilyBoundMono_M11071
import P.UniformizationRowSum_M79874
import P.ProjectionBoundOfMeasurable_M74034
import P.DistLeOfRareResidueError_M07926
import P.BoundedAndZeroSmul_M44795
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.PairingResidueWeights_M05742
import P.BoundedParameterSetAtZero_M43617
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.EnergyGapLePerturbedNormSq_M90292
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.BoundedParameterSetOfLoc_M68071
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M50030
import P.ExistsUniformTraceBound_M30734
import P.FiniteCoordinateStabilizerFinite_M94947
import P.DistTranslateScaledSum_M19375
import P.MatrixFamilyPairingComm_M10674
import P.FiltrationSumProjection_M65838
import P.UniformizationAddLeft_M71135
import P.EventFunctionalMono_M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)

theorem siegel_uniformization_coord {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : characteristic_locus → σ → Γ} (hF : siegel_uniformization_1 F)
    (α : σ) : siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

theorem residue_reduction_commutes_with_lift {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    dist_le_of_rare_residue_error p m (exists_unique_power_series_lift (v : ZMod (p ^ n)) x i) = exists_unique_power_series_lift (v : ZMod (p ^ m)) (fun l => dist_le_of_rare_residue_error p m (x l)) i := by
  simp only [prime_power_reduction_eq_cast_hom hmn, exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem sign_weight_residue_reduction {r m n : ℕ} (hmn : m ≤ n) {a : SignOrderData r} (ha : sign_order_condition_1 m a) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) :
    optional_residue_weight S n a Z v = optional_residue_weight S m a (fun ω i => dist_le_of_rare_residue_error p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [optional_residue_weight, signed_theta_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
    refine finset_sum_character_congr_1 fun α _ => ?_
    exact (com_125.Cone.filtration_sum_descends S (ha (Fin.rev α)) hmn (siegel_uniformization_coord int_109 α)).2
  | some u =>
    simp only [optional_residue_weight, theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
    refine finset_sum_character_congr_1 fun α _ => ?_
    rw [(com_125.Cone.filtration_sum_descends S (ha α) hmn (siegel_uniformization_coord (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_int_smul int_109 _) α)).2]
    congr 1
    funext ω
    exact residue_reduction_commutes_with_lift hmn u (Z ω) α

theorem nonnegative_family_bound_nsmul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (k : ℕ) : nonnegative_function_family_bound n (k • a) := by
  have h := ExtendedRiemannHypothesis_1.ProjectiveResidues.family_bound_smul_of_le ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem sign_order_condition_indicator {m : ℕ} {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) :
    sign_order_condition_1 m (sign_order_data m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  nonnegative_family_bound_nsmul (ExtendedRiemannHypothesis_1.Filter.FiniteSetMass.projection_bound_of_measurable h_arg_1708 m) _

theorem optional_residue_weight_smul {r n : ℕ} {a : SignOrderData r} (ha : sign_order_condition_1 n a) (c : ℝ≥0) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) : optional_residue_weight S n (c • a) Z v = c • optional_residue_weight S n a Z v := by
  cases v with
  | none => exact com_125.Cone.weighted_span_nnreal_smul S (fun i => ha (Fin.rev i)) c int_109
  | some u => exact com_125.Cone.weighted_span_nnreal_smul S ha c (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)

theorem bounded_parameter_finset_sum {Γ : Type} {Z : characteristic_locus → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, bou_100 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => pri_109 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ModularMeasures.exists_uniform_witt_bound_1 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem residue_array_bounded {κ r n : ℕ} (norm_kronecker_eq_mul : ℝ≥0) {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥)
    {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (hrn : r ≤ n) :
    bou_100 Z (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) := by
  unfold residue_array_element
  refine Ari_102.Pri_101.PrimeWeights.bounded_real_place_factor (fun x _ => bounded_parameter_finset_sum _ _ fun k _ => ?_) _
  refine bou_100.mono (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.bounded_optional_residue_weight S (fun i => ?_) (siegel_uniformization_coord int_109 k) _) fun ω ω' h => by rw [h]
  exact ExtendedRiemannHypothesis_1.ProjectiveResidues.family_bound_smul_of_le (com_125.Cone.PrimeMeasures.nonnegative_family_bound_mono (sign_order_condition_indicator h_arg_1708 i) hrn) _

theorem residue_array_reduction {κ r n : ℕ} (hrn : r ≤ n) (norm_kronecker_eq_mul : ℝ≥0) {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥)
    {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    residue_array_element S norm_kronecker_eq_mul 𝒥 Z = residue_array_element S norm_kronecker_eq_mul 𝒥 (fun ω k i => dist_le_of_rare_residue_error p r (Z ω k i)) := by
  unfold residue_array_element
  congr 1
  funext x
  refine finset_sum_character_congr_1 fun k _ => ?_
  exact sign_weight_residue_reduction S hrn (fun i => ExtendedRiemannHypothesis_1.ProjectiveResidues.family_bound_smul_of_le (sign_order_condition_indicator h_arg_1708 i) _) (siegel_uniformization_coord int_109 k) _

theorem projective_representation_norm (v : Fin 3) : bounded_weighted_family_estimate (faithful_killing_representation v) = 5 * (exists_bounded_projective_scaling v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [bounded_weighted_family_estimate, faithful_killing_representation, exists_bounded_projective_scaling, A, Real.coe_toNNReal'] <;> norm_num

theorem projective_residue_character_sum {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥)
    {E : characteristic_locus → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : siegel_uniformization_1 E) :
    real_place_factor p (projective_residues_1 p) (fun x => (ϖ * bounded_weighted_family_estimate (faithful_killing_representation (projective_residue_class p x))) • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • com_125.Cone.pri_103 m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) = residue_array_element S (5 * ϖ) 𝒥 E := by
  unfold residue_array_element
  congr 1
  funext x
  rw [smul_finset_sum_character]
  refine finset_sum_character_congr_1 fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • com_125.Cone.pri_103 m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      sign_order_data m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← optional_residue_weight_smul S (sign_order_condition_indicator h_arg_1708) _ (siegel_uniformization_coord hE k), projective_representation_norm]
  congr 2
  ring

end Digits

section h_arg_11114

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ]

theorem bounded_filtration_map_smul_4 (Z : characteristic_locus → Γ) (c : ℝ≥0) (z : W.M.F) : filtration_level_condition_bounded_filtration_map Z (c • z) = c • filtration_level_condition_bounded_filtration_map Z z := by
  have hp := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 z
  have hp1 : bou_100 Z (filtration_level_condition_bounded_filtration_map Z z) := hp.1
  have hp2 : matrix_family_bilinear_form z (filtration_level_condition_bounded_filtration_map Z z) = isi_100 (filtration_level_condition_bounded_filtration_map Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, bou_100 Z u → matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map Z z) u := fun u hu => hp.2.2.1 u hu
  refine FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ hp1)
    (fun v wed_100 => ?_) ?_
  · rw [MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp3 v wed_100) (NNReal.coe_nonneg c)
  · rw [MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant, hp2]
    exact le_of_eq (by ring)

theorem local_mean_square_scale_1 [W.IsDense] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {u : W.M.F} (hu : bou_100 X u) (θ c : ℝ≥0) :
    mat_100 W (c * θ) (c • u) = c • mat_100 W θ u := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hcu : bou_100 X (c • u) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul c _ hu
  rw [signed_indicator_eq_and_abs hB hcu (c * θ), signed_indicator_eq_and_abs hB hu θ, mul_smul, ← MetricCone.smul_metric_cone_box, bounded_filtration_map_smul_4]

end h_arg_11114

section prime_power_residue_condition_1

theorem modular_condition_of_reduction {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → characteristic_locus → ZMod (p ^ n)} {V : σ → characteristic_locus → ℤ} (h : prime_power_residue_condition_1 τ E V) :
    prime_power_residue_condition_1 τ (fun α ω => dist_le_of_rare_residue_error p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω hω => ?_) (h.2 α)⟩
  · refine Ari_102.number_field_zeta_condition.PrimeSet.uniform_of_surjective_additive h.1 (fun x α => dist_le_of_rare_residue_error p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact residue_reduction_add hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show dist_le_of_rare_residue_error p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [prime_power_reduction_eq_cast_hom hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show dist_le_of_rare_residue_error p m (E α ω) = derivation_residue_set (p ^ m) (V α) ω
    rw [he]
    simp only [derivation_residue_set, prime_power_reduction_eq_cast_hom hmn, map_intCast]

end prime_power_residue_condition_1

end ExtendedRiemannHypothesis_1.Filter.ModularDistribution
