module
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.ProjectionZeroImp_M71341
public import P.PolarConeSmulAdd_M19620
public import P.WeightedFiberEstimate_M51880
import P.FinsetSumCharacterCongr_M81169
public import P.ObservableRelationTrans_M86170
public import P.ScaledDistanceComparison_M31661
public import P.FinsetSumMemCone_M52545
public import P.FinsetSumCharacterCongr_M50030
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.ExistsColumnChoiceForDetProduct_M70893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : MaskedCoefficientBounds L}

theorem bounded_zero_projection_box_cone {Γ : Type} (Z : characteristic_locus → Γ) : BoxCone {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 Z y}  where
  zero := ⟨PrimeAverages.zero_mem_polar_cone, (box_cone_and_is_closed_of_bounded_parameters Z).1.zero⟩
  smul a x hx := ⟨h.polar_cone_smul_add.2.2 a x hx.1, (box_cone_and_is_closed_of_bounded_parameters Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.polar_cone_smul_add.2.1 x y hx.1 hy.1, (box_cone_and_is_closed_of_bounded_parameters Z).1.box x hx.2 y hy.2⟩

theorem smul_observable_mem {Γ Δ : Type} {T : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : Loc T) (int_109 : observable_relation Z T) (c : ℝ≥0) :
    c • witt_lift_matrix_condition h.W Z ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 T y} :=
  (bounded_zero_projection_box_cone (h := h) T).smul c _ ⟨mem_polar_cone_of_local (hT.smooth_curve_pair_function int_109), (bounded_parameter_set_of_loc (hT.smooth_curve_pair_function int_109)).mono int_109⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, characteristic_locus → Γ α} {Θ : Type} {G : characteristic_locus → Θ}

theorem independent_polar_estimate (hT : joint_observable_condition T) (hle_120 : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y}) {r : h.W.M.F} (hr : PrimeLocalAnalysis.bou_100 G r)
    (α : σ) {v u : h.W.M.F} (wed_100 : v ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y})
    (hu : u ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y}) :
    (prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.is_dense_of_hypotheses
  set x₁ := Function.update x α v
  have hK : ∀ β, BoxCone {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y} := fun β => bounded_zero_projection_box_cone (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y}, mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using wed_100
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (independent_box_cone_estimate hT hle_120 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : prime_power_fiber_scaling_finset_sum Finset.univ x₂ = u := by
    rw [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have fixed_of_lift_fixed : ∀ β (z : h.W.M.F), PrimeLocalAnalysis.bou_100 (T β) z → PrimeLocalAnalysis.bou_100 (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : prime_power_fiber_scaling_finset_sum Finset.univ x₁ ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (fun ω α => T α ω) y} :=
    (bounded_zero_projection_box_cone _).prime_power_fiber_scaling_finset_sum fun β _ => ⟨(hx₁ β).1, fixed_of_lift_fixed β _ (hx₁ β).2⟩
  have e₃ := (polar_cone_of_indep hle_120 hb.1 hu.1 (h.polar_cone_smul_add.2.1 _ _ hb.1 hu.1) hb.2 (fixed_of_lift_fixed α u hu.2) hr
    (box_cone_and_is_closed_of_bounded_parameters G).1.zero).2.2
  rw [box_zero_eq_top, box_zero_eq_top] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, box_zero_eq_top]

end Cone

section h_arg_12638
variable {h : MaskedCoefficientBounds L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, characteristic_locus → Γ α} {Θ : Type}
  {G : characteristic_locus → Θ}

theorem characteristic_height_bound {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y}) {r : h.W.M.F}
    (hr : PrimeLocalAnalysis.bou_100 G r) (hr0 : mem_polar_cone_1 r) (α : σ) {h_arg_749 : Type} {V : characteristic_locus → h_arg_749} {v : h.W.M.F} (height_cons_one_le_sum : mem_polar_cone_1 v)
    (h_mem_39 : PrimeLocalAnalysis.bou_100 V v) :
    prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (bounded_zero_projection_box_cone _).box _ ((bounded_zero_projection_box_cone _).prime_power_fiber_scaling_finset_sum fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨height_cons_one_le_sum, h_mem_39.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [exi_114, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e
    exact e.2.2

theorem masked_local_pairing_bound (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) (hT : joint_observable_condition T) (hle_120 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y}) {r : h.W.M.F}
    (hr : PrimeLocalAnalysis.bou_100 G r) (hr0 : mem_polar_cone_1 r) {y : h.W.M.F} (hy : mem_polar_cone_1 y) (α : σ) {h_arg_749 h_arg_381 : Type}
    {V : characteristic_locus → h_arg_749} {Z : characteristic_locus → h_arg_381} {v : h.W.M.F} (wed_100 : v ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y})
    (h_mem_39 : PrimeLocalAnalysis.bou_100 V v) (int_109 : Indep Z (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : observable_relation Z (T α)) (c : ℝ≥0) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W Z) ≤
      (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent
        (prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α (v ⊞₂ c • witt_lift_matrix_condition h.W Z)) ⊞₂ r)) := by
  rw [← independent_polar_estimate hT hle_120 hx hr α wed_100 (smul_observable_mem (hT.1 α) hZT c)]
  have hP := characteristic_height_bound hx hr hr0 α wed_100.1 h_mem_39
  by_cases hc : c = 0
  · subst hc
    simp [box_zero_eq_top]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ)).EventualResidueModel := (eventual_residue_model_of_local int_109.1).imp fun _ hq => hq.eval_weighted_homogeneous_scale hc'
    have hF : h.W.F ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ)) = c • witt_lift_matrix_condition h.W Z :=
      h.W.scale c _ hc (eventual_residue_model_of_local int_109.1)
    have hu : PrimeLocalAnalysis.bou_100 Z (h.W.F ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ))) := by
      rw [hF]; exact (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ (bounded_parameter_set_of_loc int_109.1)
    have hr' := projection_zero_imp hI p int_109 hp hu hP.2 hP.1.mul_volume_ball_le_lintegral_of_circle_average hy.mul_volume_ball_le_lintegral_of_circle_average
    rwa [hF, matrix_family_bilinear_form_smul_right] at hr'

theorem local_top_smul_eval (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {h_arg_372 : Type} {B : FilteredNilpotentGenerators} {Y : characteristic_locus → h_arg_372} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • c • B.exi_106 h.W)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • c • B.top h.W)) =
      t * dist (c • B.exi_106 h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.exists_column_choice_for_det_product
  have hn : (configuration_space.move (↑B.g) (configuration_space.finite_family_element ⊤ B.I)).EventualResidueModel :=
    configuration_space.EventualResidueModel.move (⟨B.I, configuration_space.finite_filtration_of_relation le_top⟩ : (configuration_space.finite_family_element ⊤ B.I).EventualResidueModel) B.g.2
  have h_loc_11923 : B.exi_106 h.W = h.W.F (configuration_space.move (↑B.g) (configuration_space.finite_family_element ⊤ B.I)) :=
    smul_eq_move_of_eventual_residue_model B.g ⟨B.I, configuration_space.finite_filtration_of_relation le_top⟩
  have h_loc_20666 : B.top h.W = h.W.F (configuration_space.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, MetricCone.dist_smul_smul]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.eval_weighted_homogeneous_scale hk'
    have ht' := (eventual_residue_model_of_local hL).imp fun _ hq => hq.eval_weighted_homogeneous_scale hk'
    rw [h_loc_11923, h_loc_20666, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (eventual_residue_model_of_local hL), hI p _ _ hn' ht',
      normalize_eq_self_of_zero (h.W.eventual_residue_invariants hn').1, normalize_eq_self_of_zero (h.W.eventual_residue_invariants ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (eventual_residue_model_of_local hL), MetricCone.dist_smul_smul]
    push_cast
    ring

theorem masked_local_parameter_bound (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) (hT : joint_observable_condition T) (hle_120 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y}) {r : h.W.M.F}
    (hr : PrimeLocalAnalysis.bou_100 G r) (hr0 : mem_polar_cone_1 r) {y : h.W.M.F} (hy : mem_polar_cone_1 y) (α : σ) {h_arg_749 h_arg_372 : Type} [Fintype h_arg_372]
    {V : characteristic_locus → h_arg_749} {Y : characteristic_locus → h_arg_372} {v : h.W.M.F} (wed_100 : v ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y})
    (h_mem_39 : PrimeLocalAnalysis.bou_100 V v) (h_mem_1021 : siegel_uniformization_1 Y) (hY : Indep Y (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_loc_12477 : observable_relation Y (T α)) (hyV : PrimeLocalAnalysis.bou_100 (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent
        (prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α (v ⊞₂ c • witt_lift_matrix_condition h.W Y)) ⊞₂ r)) ≤
      (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.is_dense_of_hypotheses
  rw [← independent_polar_estimate hT hle_120 hx hr α wed_100 (smul_observable_mem (hT.1 α) h_loc_12477 c)]
  have hP := characteristic_height_bound hx hr hr0 α wed_100.1 h_mem_39
  set P := prime_power_fiber_scaling_finset_sum Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_mem_1976⟩ := h_mem_1021.periodic_relation_of_coefficients hY
  have h_loc_20666 : B.top h.W = witt_lift_matrix_condition h.W Y := hB.top
  have hsum : c • B.exi_106 h.W ⊞₂ c • B.top h.W = 0 := compatible_pair_smul_1 (PrimeIndexedMeasures.boundary_add_top_eq_zero B) c
  have h_loc_8070 : ∀ z : h.W.M.F, PrimeLocalAnalysis.bou_100 (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      MetricCone.HomogeneousEliminationData (c • B.exi_106 h.W) (c • B.top h.W) z := fun z hz => by
    have hq := PrimeIndexedMeasures.elimination_data_of_compatible_pair B.adj_100 (FilteredNilpotentGenerators.local_affine_relation (hz.exists_common_exceptional_integer h_mem_1976))
    unfold MetricCone.HomogeneousEliminationData at hq ⊢
    rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
    linear_combination (c : ℝ) * hq
  have h_loc_6307 := h_loc_8070 P hP.2
  have hon : B.power_series_evaluation_condition (B.top h.W) := by
    rw [h_loc_20666]; exact (bounded_parameter_set_of_loc h_mem_1021.1).on hB.ge
  have h_loc_9438 : MetricCone.HomogeneousEliminationData (c • B.exi_106 h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := PrimeIndexedMeasures.elimination_of_disjoint hon
    unfold MetricCone.HomogeneousEliminationData at hq ⊢
    rw [bilinear_form_smul_invariant, bilinear_form_smul_invariant]
    linear_combination (c : ℝ) * c * hq
  have h_loc_10382 : (B.top h.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [h_loc_20666]; exact (mem_polar_cone_of_local h_mem_1021.1).mul_volume_ball_le_lintegral_of_circle_average
  have h_loc_15850 : (B.exi_106 h.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have hq := congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (PrimeIndexedMeasures.boundary_add_top_eq_zero (W := h.W) B)
    rw [Mri_100.filtration_sum_projection, h_loc_10382, Mri_100.projection_eq_zero_of_galois, add_zero] at hq
    exact hq
  have h_loc_9859 : (P ⊞₂ c • B.top h.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hP.1.mul_volume_ball_le_lintegral_of_circle_average, h_loc_10382, mul_zero, add_zero]
  have exists_bounded_integer_kernel_generators := scaled_distance_comparison (h.exists_alg_closed_valuation_extension p) h_loc_9859 (by rw [Mri_100.residue_weight_eq_succ, h_loc_15850, mul_zero])
    (by rw [Mri_100.residue_weight_eq_succ, h_loc_10382, mul_zero]) hy.mul_volume_ball_le_lintegral_of_circle_average hsum (local_top_smul_eval hI p hB c) (HomogeneousEliminationData.box hsum h_loc_6307 h_loc_9438)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.exi_106 h.W = P := by
    rw [HomogeneousEliminationData.indep_pair_reassoc hsum h_loc_6307 h_loc_9438, binary_sum_comm (c • B.top h.W), hsum, box_zero_eq_top]
  have h_loc_7254 : matrix_family_bilinear_form y (c • B.exi_106 h.W) = 0 := by
    have hq := PrimeIndexedMeasures.elimination_data_of_compatible_pair B.adj_100 (FilteredNilpotentGenerators.local_affine_relation (hyV.exists_common_exceptional_integer h_mem_1976))
    have h0 : matrix_family_bilinear_form y (witt_lift_matrix_condition h.W Y) = 0 := (bilinear_pair_of_indep hY.symm hyV).2
    unfold MetricCone.HomogeneousEliminationData at hq
    rw [h_loc_20666, h0, zero_add] at hq
    rw [matrix_family_bilinear_form_smul_right, hq, mul_zero]
  rw [e, h_loc_7254, add_zero, h_loc_20666] at exists_bounded_integer_kernel_generators
  exact exists_bounded_integer_kernel_generators

theorem polar_cone_independent_coordinates (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) (hT : joint_observable_condition T) (hle_120 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : PrimeLocalAnalysis.bou_100 G r) (hr0 : mem_polar_cone_1 r) {y : h.W.M.F} (hy : mem_polar_cone_1 y) {h_arg_749 h_arg_381 : σ → Type}
    {V : ∀ α, characteristic_locus → h_arg_749 α} {Z : ∀ α, characteristic_locus → h_arg_381 α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y}) (hV : ∀ α, PrimeLocalAnalysis.bou_100 (V α) (x₀ α))
    (int_109 : ∀ α, Indep (Z α) (exi_114 (V α) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, observable_relation (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (Z α)) ≤
      (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent
        (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => x₀ α ⊞₂ c α • witt_lift_matrix_condition h.W (Z α)) ⊞₂ r)) := by
  refine update_gain_ge (fun x => (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α h_loc_1049
  set row_state_condition : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • witt_lift_matrix_condition h.W (Z β) else x₀ β
  have hmem : ∀ β, row_state_condition β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [row_state_condition, hb, ↓reduceIte]
      exact (bounded_zero_projection_box_cone _).box _ (hx₀ β) _ (smul_observable_mem (hT.1 β) (hZT β) (c β))
    · simp only [row_state_condition, hb, ↓reduceIte]
      exact hx₀ β
  have hs := masked_local_pairing_bound hI p hT hle_120 hmem hr hr0 hy α (hx₀ α) (hV α) (int_109 α) (hZT α) (c α)
  have e : Function.update row_state_condition α (x₀ α) = row_state_condition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [row_state_condition, h_loc_1049]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem polar_cone_family_estimate_1 (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) (hT : joint_observable_condition T) (hle_120 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : PrimeLocalAnalysis.bou_100 G r) (hr0 : mem_polar_cone_1 r) {y : h.W.M.F} (hy : mem_polar_cone_1 y) {h_arg_749 h_arg_372 : σ → Type}
    [∀ α, Fintype (h_arg_372 α)] {V : ∀ α, characteristic_locus → h_arg_749 α} {Y : ∀ α, characteristic_locus → h_arg_372 α} {v : σ → h.W.M.F}
    (wed_100 : ∀ α, v α ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T α) y}) (hV : ∀ α, PrimeLocalAnalysis.bou_100 (V α) (v α))
    (h_mem_1021 : ∀ α, siegel_uniformization_1 (Y α)) (hY : ∀ α, Indep (Y α) (exi_114 (V α) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_loc_12477 : ∀ α, observable_relation (Y α) (T α))
    (hyV : ∀ α, PrimeLocalAnalysis.bou_100 (exi_114 (V α) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent
        (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => v α ⊞₂ c α • witt_lift_matrix_condition h.W (Y α)) ⊞₂ r)) ≤
      (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ v ⊞₂ r)) := by
  have hs := update_gain_ge (fun x => (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • witt_lift_matrix_condition h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α h_loc_1049
  set row_state_condition : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • witt_lift_matrix_condition h.W (Y β)
  have hmem : ∀ β, row_state_condition β ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [row_state_condition, hb, ↓reduceIte]
      exact wed_100 β
    · simp only [row_state_condition, hb, ↓reduceIte]
      exact (bounded_zero_projection_box_cone _).box _ (wed_100 β) _ (smul_observable_mem (hT.1 β) (h_loc_12477 β) (c β))
  have hk := masked_local_parameter_bound hI p hT hle_120 hmem hr hr0 hy α (wed_100 α) (hV α) (h_mem_1021 α) (hY α) (h_loc_12477 α) (hyV α) (c α)
  have e : Function.update row_state_condition α (v α ⊞₂ c α • witt_lift_matrix_condition h.W (Y α)) = row_state_condition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [row_state_condition, h_loc_1049]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem observable_relation_transfer {h_arg_14329 : σ → Type} {X : ∀ α, characteristic_locus → h_arg_14329 α} {y : h.W.M.F} (hy : PrimeLocalAnalysis.bou_100 (fun ω α => X α ω) y)
    (h_loc_732 : ∀ β, observable_relation (X β) (T β)) (α : σ) {h_arg_749 : Type} {V : characteristic_locus → h_arg_749} (h_loc_2253 : observable_relation (X α) V) :
    PrimeLocalAnalysis.bou_100 (exi_114 V (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [exi_114, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_loc_2253 ω ω' e.1
  · exact h_loc_732 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end h_arg_12638

end com_125.Field.Quantitative_1
