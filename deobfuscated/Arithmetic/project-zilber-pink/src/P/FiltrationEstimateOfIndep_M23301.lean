module

public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumMemCone_M52545
public import P.SatisfiesMaskedBounds_M82434
public import P.DistLeOfObservableFamilyClose_M80661
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.SiegelUniformizationCoordinate_M48199
public import P.NonnegativeFamilyBoundZero_M16394

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem finset_sum_character_zero_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι) :
    prime_power_fiber_scaling_finset_sum s (fun _ : ι => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem joint_observable_of_uniformization_3 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : joint_observable_condition X := by
  refine ⟨fun α => (siegel_uniformization_coordinate_3 hU α).1, fun c => ?_⟩
  have h1 : thi_100 (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, thi_100 (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(siegel_uniformization_coordinate_3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem projection_kernel_box_cone (A : DenseRationalPlaceSystem) : BoxCone {x : A.M.F | x.mul_volume_ball_le_lintegral_of_circle_average = 0} where
  zero := Mri_100.projection_eq_zero_of_galois
  smul c x hx := by
    show (c • x).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, show x.mul_volume_ball_le_lintegral_of_circle_average = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, show x.mul_volume_ball_le_lintegral_of_circle_average = 0 from hx, show y.mul_volume_ball_le_lintegral_of_circle_average = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem iterate_projection_eq_zero (A : DenseRationalPlaceSystem) {Γ : σ → Type} (Z : ∀ α, characteristic_locus → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (exists_iterate_close_to_constant A.toNormalizedMeasureAction Z t).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (projection_kernel_box_cone A).prime_power_fiber_scaling_finset_sum fun j _ => (projection_kernel_box_cone A).smul _ _ (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem loc_apply {Γ : σ → Type} {E : characteristic_locus → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem filtration_estimate_of_indep {A : DenseRationalPlaceSystem} {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (int_109 : joint_observable_condition Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z α) (x α)) (hy : ∀ α, (y α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z α) (y α)) :
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ y = prime_power_fiber_scaling_finset_sum Finset.univ (fun α => x α ⊞₂ y α) ∧
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2 = ∑ α, isi_100 (x α) ^ 2 ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ y) = ∑ α, matrix_family_bilinear_form (x α) (y α) := by
  have hx' : ∀ α, bou_100 (Z α) (x α) ∧ (x α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, bou_100 (Z α) (y α) ∧ (y α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, bou_100 (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun α => ⟨(box_cone_and_is_closed_of_bounded_parameters (Z α)).1.zero, Mri_100.projection_eq_zero_of_galois⟩
  obtain ⟨-, hip, height_bound_scaled_monomial⟩ := bounded_coordinate_family_estimate A int_109 hx' hy'
  obtain ⟨hd, -, -⟩ := bounded_coordinate_family_estimate A int_109 hx' h0
  refine ⟨height_bound_scaled_monomial, ?_, hip⟩
  rw [finset_sum_character_zero_1] at hd
  simpa [isi_100] using hd

theorem uniform_of_solvable_relation {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, characteristic_locus → Γ α}
    {B : ∀ α, characteristic_locus → Δ α} (hA : siegel_uniformization_1 fun ω α => A α ω) (hB : ∀ α, observable_relation (B α) (A α)) (h_ne_zero_1238 : ∀ α, siegel_uniformization_1 (B α)) :
    siegel_uniformization_1 fun ω α => B α ω := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies (joint_iff_marginals_and_independence.mp hA).2
  have h_loc_15222 : ∀ α, DependsOn (prime_power_lift_condition_reindex g (B α)) (I α : Set prime_measure_index) := fun α =>
    FiniteMeasureModels.depends_on_of_observable (h_linIndep_45 α) fun ω ω' h => hB α _ _ h
  have hI : joint_observable_condition fun α => prime_power_lift_condition_reindex g (B α) := FiniteMeasureModels.independent_of_disjoint_dependencies h_loc_15222 hd
  have hU : siegel_uniformization_1 fun ω α => prime_power_lift_condition_reindex g (B α) ω := joint_iff_marginals_and_independence.mpr ⟨fun α => (h_ne_zero_1238 α).prime_power_lift_condition_reindex g, hI⟩
  have hU' := hU.prime_power_lift_condition_reindex g⁻¹
  convert hU' using 1
  funext ω α
  simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def FlatUltrafilterModel.weighted_approximation_family (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, characteristic_locus → ZMod (q α)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • (J α).Y (X α)

theorem FlatUltrafilterModel.weighted_approximation_coordinates (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : characteristic_locus → (∀ α, ZMod (q α)) => w.weighted_approximation_family J s fun α ω => E ω α) := by
  intro g E hE
  unfold FlatUltrafilterModel.weighted_approximation_family
  rw [smul_finset_sum_character_1]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (siegel_uniformization_coordinate_3 (X := fun α ω => E ω α) hE α)]
  rfl

theorem FlatUltrafilterModel.invariant_approximation_mem_polar_cone (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : (w.weighted_approximation_family J s X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  exact w.projection_weighted_sum_eq_zero Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (siegel_uniformization_coordinate_3 hU α)

theorem FlatUltrafilterModel.bounded_parameters_of_uniformization (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : bou_100 (fun ω α => X α ω) (w.weighted_approximation_family J s X) := by
  exact (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ => (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _
    (((J α).fix (X α) (siegel_uniformization_coordinate_3 hU α)).mono fun ω ω' h => congrFun h α)

theorem FlatUltrafilterModel.weighted_approximation_norm_sq_le (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, characteristic_locus → ZMod (q α)} (hU : siegel_uniformization_1 fun ω α => X α ω) :
    isi_100 (w.weighted_approximation_family J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (profile_comparison sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : joint_observable_condition X := joint_observable_of_uniformization_3 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [Mri_100.residue_weight_eq_succ, (J α).mean (X α) (siegel_uniformization_coordinate_3 hU α), mul_zero],
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((J α).fix (X α) (siegel_uniformization_coordinate_3 hU α))⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hc hc
  unfold FlatUltrafilterModel.weighted_approximation_family
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J α) (siegel_uniformization_coordinate_3 hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have form_nonneg_of_mem : 0 ≤ isi_100 ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [gauss_valuation_smul, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : isi_100 ((J α).Y (X α)) ^ 2 ≤ profile_comparison sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * isi_100 ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * isi_100 ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq form_nonneg_of_mem
    _ ≤ (s₀ : ℝ) ^ 2 * (profile_comparison sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem equivariant_intermediate_filtration {A : DenseRationalPlaceSystem} (s : σ → ℝ≥0) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → (∀ α, ZMod (q α)) => exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (loc_apply hE.1 α)]
    rfl
  · exact mem_polar_cone_of_eq_zero A.prod (iterate_projection_eq_zero A _ (fun α => loc_apply hE.1 α) s)

private theorem exists_list_filtration_gluing {A : DenseRationalPlaceSystem} {ι : Type} [DecidableEq ι] (I : ι → Finset prime_measure_index)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → configuration_space prime_measure_index)
    (hy : ∀ a, (y a).FiniteLeftContinuousFiltration (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, A.toNormalizedMeasureAction.map_eq_zero_of_condition⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : configuration_space prime_measure_index, xa.FiniteLeftContinuousFiltration (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, by rw [h0, MetricCone.nnreal_zero_smul]; exact A.toNormalizedMeasureAction.map_eq_zero_of_condition⟩
      · exact ⟨(y a).eval_weighted_homogeneous_scale (s a), (hy a).eval_weighted_homogeneous_scale (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toNormalizedMeasureAction.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toNormalizedMeasureAction.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem masked_bounds_of_iterate {A : DenseRationalPlaceSystem} (s : σ → ℝ≥0) {E : characteristic_locus → (∀ α, ZMod (q α))} (hE : siegel_uniformization_1 E) :
    satisfies_masked_bounds A (exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E ω α) s) := by
  classical
  have hI : joint_observable_condition fun α ω => E ω α := joint_observable_of_uniformization_3 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => loc_apply hE.1 α
  have hy : ∀ α, (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g fun ω => E ω α))).FiniteLeftContinuousFiltration (I α) :=
    fun α => configuration_space.filtration_of_evaluation_condition (depends_on_iff_kernel_condition.mp (h_linIndep_45 α))
  obtain ⟨x, hx, hF⟩ := exists_list_filtration_gluing (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E ω α) s =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • A.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g fun ω => E ω α))) := by
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (hL α)]
    rfl
  have hP : x.EventualResidueModel := ⟨_, hx⟩
  have hx' : A.F x = g • exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : admissible_permutation (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toNormalizedMeasureAction.configuration_map_equivariant (g⁻¹) hP, ← A.toNormalizedMeasureAction.smul_eq_left_mul_matrix, hx', inv_smul_smul]

private theorem projection_pair_smul {A : DenseRationalPlaceSystem} {Γ Δ : Type} {X : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • witt_lift_matrix_condition A.toNormalizedMeasureAction X ⊞₂ (t + r) • witt_lift_matrix_condition A.toNormalizedMeasureAction Y =
      t • witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 X Y) ⊞₂ r • witt_lift_matrix_condition A.toNormalizedMeasureAction Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : mem_polar_cone_1 (t • witt_lift_matrix_condition A.toNormalizedMeasureAction X) :=
    mem_polar_cone_of_eq_zero A.prod ((projection_kernel_box_cone A).smul _ _ (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hX)).1)
  rw [← smul_add_smul_same, (indep_dist_and_assoc h hN ((box_cone_and_is_closed_of_bounded_parameters X).1.smul _ _ (bounded_parameter_set_of_loc hX))
    ((box_cone_and_is_closed_of_bounded_parameters Y).1.smul _ _ (bounded_parameter_set_of_loc hY)) ((box_cone_and_is_closed_of_bounded_parameters Y).1.smul _ _ (bounded_parameter_set_of_loc hY))).2, ← smul_metric_cone_box,
    ← (independent_sum_and_orthogonality h).1]

private theorem iterate_add_scaled_valuation {A : DenseRationalPlaceSystem} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : characteristic_locus → (∀ α, ZMod (q α))} (hV : siegel_uniformization_1 (exi_114 V E')) :
    exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => V ω α) s ⊞₂ s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction E' =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => E' ω α) := by
  have hle_121 : siegel_uniformization_1 E' := siegel_uniformization_1.snd hV
  have h_loc_18201 : ∀ α, Loc fun ω => E' ω α := fun α => loc_apply hle_121.1 α
  have h_loc_21044 : ∀ α, Loc fun ω => V ω α := fun α => loc_apply (siegel_uniformization_1.exists_level_three_translate hV).1 α
  have h_loc_13395 : joint_observable_condition fun α ω => E' ω α := ((joint_iff_marginals_and_independence (E := fun α ω => E' ω α)).mp hle_121).2
  have h1 : exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E' ω α) 1 = witt_lift_matrix_condition A.toNormalizedMeasureAction E' := first_iterate_eq_joint_value A.toNormalizedMeasureAction h_loc_13395 h_loc_18201
  have hF : s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction E' =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => E' ω α) := by
    rw [← h1]
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : siegel_uniformization_1 fun ω α => (V ω α, E' ω α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hV e
  have hIP : joint_observable_condition fun α ω => (V ω α, E' ω α) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, bou_100 (fun ω => (V ω α, E' ω α)) (s α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => V ω α)) ∧
      (s α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => V ω α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_loc_21044 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (projection_kernel_box_cone A).smul _ _ (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_21044 α))).1⟩
  have hx' : ∀ α, bou_100 (fun ω => (V ω α, E' ω α)) (s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => E' ω α)) ∧
      (s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => E' ω α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_loc_18201 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (projection_kernel_box_cone A).smul _ _ (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_18201 α))).1⟩
  obtain ⟨-, -, hb⟩ := bounded_coordinate_family_estimate A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (siegel_uniformization_1.alg_100 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := projection_pair_smul (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem weighted_le_smul_uniform {A : DenseRationalPlaceSystem} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : characteristic_locus → (∀ α, ZMod (q α)) => exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => E ω α) s)
      (fun E => s₀ • witt_lift_matrix_condition A.toNormalizedMeasureAction E) := by
  intro E E' h
  have hD : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := siegel_uniformization_1.siegel_uniformization_add_right_function h id
  refine (iterate_add_scaled_valuation hs hD).trans (Eq.trans ?_ (iterate_add_scaled_valuation hs h).symm)
  refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun α => ?_)
  have f1 : observable_relation (exi_114 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (exi_114 (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : observable_relation (exi_114 (fun ω => E ω α) fun ω => E' ω α) (exi_114 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [valuation_matrix_eq_of_same_fibers f1 f2]

end com_125
