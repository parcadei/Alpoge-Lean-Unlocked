module
public import P.ExistsUniformWeightPowerBound_M89921
public import P.FinsetSumMemCone_M52545
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.DistLeOfObservableFamilyClose_M80661
public import P.BoundedCoordinateFamilyEstimate_M26657
public import P.UniformCoordinatesAtGoodPrime_M47719
public import P.FiltrationEstimateOfIndep_M23301

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem finset_sum_character_zero_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι) :
    prime_power_fiber_scaling_finset_sum s (fun _ : ι => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem joint_observable_of_uniformization_3 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, characteristic_locus → Γ α}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : joint_observable_condition X :=
  ((joint_iff_marginals_and_independence (E := X)).mp hU).2

private theorem uniformization_row_sum {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, characteristic_locus → Γ α}
    (hX : siegel_uniformization_1 fun o α => X α o) (α : σ) : siegel_uniformization_1 (X α) := by
  exact (joint_iff_marginals_and_independence.mp hX).1 α

private theorem zero_mem_polar_cone (h : MaskedCoefficientBounds L) : mem_polar_cone_1 (0 : h.W.M.F) := by
  have h0 : mem_polar_cone_1 (witt_lift_matrix_condition h.W (fun _ : characteristic_locus => ())) := mem_polar_cone_of_local ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.polar_cone_smul_add).2.2 0 _ h0
  rwa [MetricCone.nnreal_zero_smul] at this

private theorem polar_cone_is_box_cone (h : MaskedCoefficientBounds L) : BoxCone {x : h.W.M.F | mem_polar_cone_1 x} where
  zero := zero_mem_polar_cone h
  smul c x hx := (h.toExt.polar_cone_smul_add).2.2 c x hx
  box x hx y hy := (h.toExt.polar_cone_smul_add).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem weighted_iterate_mem_polar (h : MaskedCoefficientBounds L) {Γ : σ → Type} (Z : ∀ α, characteristic_locus → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : mem_polar_cone_1 (exists_iterate_close_to_constant h.W Z t) :=
  (polar_cone_is_box_cone h).prime_power_fiber_scaling_finset_sum fun j _ => (polar_cone_is_box_cone h).smul _ _ (mem_polar_cone_of_local (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem loc_apply {Γ : σ → Type} {E : characteristic_locus → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem filtration_estimate_of_indep {h : MaskedCoefficientBounds L} {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (int_109 : joint_observable_condition Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) (hy : ∀ α, mem_polar_cone_1 (y α) ∧ bou_100 (Z α) (y α)) :
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ y = prime_power_fiber_scaling_finset_sum Finset.univ (fun α => x α ⊞₂ y α) ∧
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2 = ∑ α, isi_100 (x α) ^ 2 ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ y) = ∑ α, matrix_family_bilinear_form (x α) (y α) := by
  have hx' : ∀ α, bou_100 (Z α) (x α) ∧ mem_polar_cone_1 (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, bou_100 (Z α) (y α) ∧ mem_polar_cone_1 (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, bou_100 (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ mem_polar_cone_1 ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(box_cone_and_is_closed_of_bounded_parameters (Z α)).1.zero, zero_mem_polar_cone h⟩
  obtain ⟨-, hip, height_bound_scaled_monomial⟩ := bounded_coordinate_family_estimate h int_109 hx' hy'
  obtain ⟨hd, -, -⟩ := bounded_coordinate_family_estimate h int_109 hx' h0
  refine ⟨height_bound_scaled_monomial, ?_, hip⟩
  rw [finset_sum_character_zero_1] at hd
  simpa [isi_100] using hd

variable (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def FlatUltrafilterModel.weighted_approximation_family (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • (J α).Y (X α)

theorem FlatUltrafilterModel.weighted_approximation_coordinates (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : characteristic_locus → (∀ α, mem_of_coordinate_extension w.D (q α)) => w.weighted_approximation_family J s fun α ω => E ω α) := by
  intro g E hE
  unfold FlatUltrafilterModel.weighted_approximation_family
  rw [smul_finset_sum_character_1]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (uniformization_row_sum (X := fun α ω => E ω α) hE α)]
  rfl

theorem FlatUltrafilterModel.invariant_approximation_mem_polar_cone (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : mem_polar_cone_1 (w.weighted_approximation_family J s X) :=
  (polar_cone_is_box_cone w.toMaskedCoefficientBounds).prime_power_fiber_scaling_finset_sum fun α _ => (polar_cone_is_box_cone w.toMaskedCoefficientBounds).smul _ _
    ((J α).preserved_under_nonneg_shift (X α) (uniformization_row_sum hU α))

theorem FlatUltrafilterModel.bounded_parameters_of_uniformization (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
    (hU : siegel_uniformization_1 fun ω α => X α ω) : bou_100 (fun ω α => X α ω) (w.weighted_approximation_family J s X) := by
  exact (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ => (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _
    (((J α).fix (X α) (uniformization_row_sum hU α)).mono fun ω ω' h => congrFun h α)

theorem FlatUltrafilterModel.weighted_approximation_norm_sq_le (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hU : siegel_uniformization_1 fun ω α => X α ω) :
    isi_100 (w.weighted_approximation_family J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (profile_comparison sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : joint_observable_condition X := joint_observable_of_uniformization_3 hU
  have hc : ∀ α, mem_polar_cone_1 (s α • (J α).Y (X α)) ∧ bou_100 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(polar_cone_is_box_cone w.toMaskedCoefficientBounds).smul _ _ ((J α).preserved_under_nonneg_shift (X α) (uniformization_row_sum hU α)),
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((J α).fix (X α) (uniformization_row_sum hU α))⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hI hc hc
  unfold FlatUltrafilterModel.weighted_approximation_family
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J α) (uniformization_row_sum hU α))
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

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem equivariant_intermediate_filtration {h : MaskedCoefficientBounds L} (s : σ → ℝ≥0) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → (∀ α, G α) => exists_iterate_close_to_constant h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (loc_apply hE.1 α)]
    rfl
  · exact weighted_iterate_mem_polar h _ (fun α => loc_apply hE.1 α) s

private theorem exists_list_filtration_gluing {h : MaskedCoefficientBounds L} {ι : Type} [DecidableEq ι] (I : ι → Finset prime_measure_index)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → configuration_space prime_measure_index)
    (hy : ∀ a, (y a).FiniteLeftContinuousFiltration (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, h.W.map_eq_zero_of_condition⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : configuration_space prime_measure_index, xa.FiniteLeftContinuousFiltration (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, by rw [h0, MetricCone.nnreal_zero_smul]; exact h.W.map_eq_zero_of_condition⟩
      · exact ⟨(y a).eval_weighted_homogeneous_scale (s a), (hy a).eval_weighted_homogeneous_scale (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem masked_bounds_of_iterate {h : MaskedCoefficientBounds L} (s : σ → ℝ≥0) {E : characteristic_locus → (∀ α, G α)} (hE : siegel_uniformization_1 E) :
    satisfies_masked_bounds h (exists_iterate_close_to_constant h.W (fun α ω => E ω α) s) := by
  classical
  have hI : joint_observable_condition fun α ω => E ω α := joint_observable_of_uniformization_3 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => loc_apply hE.1 α
  have hy : ∀ α, (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g fun ω => E ω α))).FiniteLeftContinuousFiltration (I α) :=
    fun α => configuration_space.filtration_of_evaluation_condition (depends_on_iff_kernel_condition.mp (h_linIndep_45 α))
  obtain ⟨x, hx, hF⟩ := exists_list_filtration_gluing (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • exists_iterate_close_to_constant h.W (fun α ω => E ω α) s =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • h.W.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g fun ω => E ω α))) := by
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (hL α)]
    rfl
  have hP : x.EventualResidueModel := ⟨_, hx⟩
  have hx' : h.W.F x = g • exists_iterate_close_to_constant h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : admissible_permutation (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.configuration_map_equivariant (g⁻¹) hP, ← h.W.smul_eq_left_mul_matrix, hx', inv_smul_smul]

private theorem projection_pair_smul {h : MaskedCoefficientBounds L} {Γ Δ : Type} {X : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • witt_lift_matrix_condition h.W X ⊞₂ (t + r) • witt_lift_matrix_condition h.W Y = t • witt_lift_matrix_condition h.W (exi_114 X Y) ⊞₂ r • witt_lift_matrix_condition h.W Y := by
  haveI : h.W.IsDense := h.toExt.is_dense_of_hypotheses
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : mem_polar_cone_1 (t • witt_lift_matrix_condition h.W X) := (polar_cone_is_box_cone h).smul _ _ (mem_polar_cone_of_local hX)
  rw [← smul_add_smul_same, (indep_dist_and_assoc hi hN ((box_cone_and_is_closed_of_bounded_parameters X).1.smul _ _ (bounded_parameter_set_of_loc hX))
    ((box_cone_and_is_closed_of_bounded_parameters Y).1.smul _ _ (bounded_parameter_set_of_loc hY)) ((box_cone_and_is_closed_of_bounded_parameters Y).1.smul _ _ (bounded_parameter_set_of_loc hY))).2, ← smul_metric_cone_box,
    ← (independent_sum_and_orthogonality hi).1]

private theorem iterate_add_scaled_valuation {h : MaskedCoefficientBounds L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : characteristic_locus → (∀ α, G α)} (hV : siegel_uniformization_1 (exi_114 V E')) :
    exists_iterate_close_to_constant h.W (fun α ω => V ω α) s ⊞₂ s₀ • witt_lift_matrix_condition h.W E' =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • witt_lift_matrix_condition h.W (exi_114 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • witt_lift_matrix_condition h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.is_dense_of_hypotheses
  have hle_121 : siegel_uniformization_1 E' := siegel_uniformization_1.snd hV
  have h_loc_18201 : ∀ α, Loc fun ω => E' ω α := fun α => loc_apply hle_121.1 α
  have h_loc_21044 : ∀ α, Loc fun ω => V ω α := fun α => loc_apply (siegel_uniformization_1.exists_level_three_translate hV).1 α
  have h_loc_13395 : joint_observable_condition fun α ω => E' ω α := ((joint_iff_marginals_and_independence (E := fun α ω => E' ω α)).mp hle_121).2
  have h1 : exists_iterate_close_to_constant h.W (fun α ω => E' ω α) 1 = witt_lift_matrix_condition h.W E' := first_iterate_eq_joint_value h.W h_loc_13395 h_loc_18201
  have hF : s₀ • witt_lift_matrix_condition h.W E' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => s₀ • witt_lift_matrix_condition h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : siegel_uniformization_1 fun ω α => (V ω α, E' ω α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hV e
  have hIP : joint_observable_condition fun α ω => (V ω α, E' ω α) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, bou_100 (fun ω => (V ω α, E' ω α)) (s α • witt_lift_matrix_condition h.W (fun ω => V ω α)) ∧
      mem_polar_cone_1 (s α • witt_lift_matrix_condition h.W (fun ω => V ω α)) := fun α =>
    ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_loc_21044 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (polar_cone_is_box_cone h).smul _ _ (mem_polar_cone_of_local (h_loc_21044 α))⟩
  have hx' : ∀ α, bou_100 (fun ω => (V ω α, E' ω α)) (s₀ • witt_lift_matrix_condition h.W (fun ω => E' ω α)) ∧
      mem_polar_cone_1 (s₀ • witt_lift_matrix_condition h.W (fun ω => E' ω α)) := fun α =>
    ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_loc_18201 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (polar_cone_is_box_cone h).smul _ _ (mem_polar_cone_of_local (h_loc_18201 α))⟩
  obtain ⟨-, -, hb⟩ := bounded_coordinate_family_estimate h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (siegel_uniformization_1.alg_100 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := projection_pair_smul (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem weighted_le_smul_uniform {h : MaskedCoefficientBounds L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : characteristic_locus → (∀ α, G α) => exists_iterate_close_to_constant h.W (fun α ω => E ω α) s) (fun E => s₀ • witt_lift_matrix_condition h.W E) := by
  intro E E' hE
  have hD : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := siegel_uniformization_1.siegel_uniformization_add_right_function hE id
  refine (iterate_add_scaled_valuation hs hD).trans (Eq.trans ?_ (iterate_add_scaled_valuation hs hE).symm)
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

end com_125.Field.Quantitative_1
