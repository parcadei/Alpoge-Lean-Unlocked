module

public import P.Core_M31343
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace Ari_102.FiniteIntegration
open MetricCone configuration_space
set_option warn.classDefReducibility false

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x y w : configuration_space N}

omit [DecidableEq N] in
theorem filtration_eq_of_pos (h : x.FiniteLeftContinuousFiltration I) {t : ℝ} (ht : 0 < t) : x.relative_differential_annulus_bound I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem annulus_bound_eq_integral_tuple (hx : x.ProjectiveKobayashiChain) {t : ℝ} (ht : t ≤ 0) : x.relative_differential_annulus_bound I t = exists_integral_tuple_of_valuation_bound I := by
  rw [configuration_space.relative_differential_annulus_bound, hx.2 t ht, bot_sup_eq]

theorem exceptional_inf_eq_bot (I : Finset N) : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then coefficient_order_condition.invariant_pair_approximation_iff.1 e.1 n hn else coefficient_order_condition.uniform_criterion_iff_congruent.1 e.2 n hn

def mat_100 (φ : ℝ → RelationTerm N) : configuration_space N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem extension_eq_of_pos (φ : ℝ → RelationTerm N) {t : ℝ} (ht : 0 < t) : mat_100 φ t = φ t := ite_eq_right ht.not_ge

theorem kobayashi_chain_properties {φ : ℝ → RelationTerm N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).power_series_evaluation_condition I) : (mat_100 φ).ProjectiveKobayashiChain ∧ (mat_100 φ).FiniteLeftContinuousFiltration I := by
  have neg : ∀ t ≤ 0, mat_100 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (mat_100 φ).FiniteLeftContinuousFiltration I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [extension_eq_of_pos φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [extension_eq_of_pos φ hs, extension_eq_of_pos φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (extension_eq_of_pos φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [extension_eq_of_pos φ ht, extension_eq_of_pos φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [extension_eq_of_pos φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [configuration_space.relative_differential_annulus_bound, neg t ht, bot_sup_eq, exceptional_inf_eq_bot]

def exists_field_extension_of_integral (I : Finset N) (x : configuration_space N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ exists_uniform_residue_bound I (x t)}

theorem parameter_le_threshold (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ exists_field_extension_of_integral I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, residue_bound_top_1] at h₂
  exact absurd hr h₂.not_gt

theorem local_extension_set_bdd_above (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : 0 < r) : BddAbove (exists_field_extension_of_integral I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => parameter_le_threshold h.mono hT hr ht⟩

theorem sup_extension_nonneg (r : ℝ) : 0 ≤ sSup (exists_field_extension_of_integral I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem rounded_index_bound_of_not_mem (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : 0 < r) : x.hom_congruence_of_trace_nondegenerate I r = sSup (exists_field_extension_of_integral I x r) := by
  rw [configuration_space.hom_congruence_of_trace_nondegenerate]
  rcases le_or_gt r (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)) with hle | hgt
  · have h_loc_4613 : {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)} = Set.Iic 0 ∪ exists_field_extension_of_integral I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [annulus_bound_eq_integral_tuple hx ht, hle, ht]
      · simp [filtration_eq_of_pos h ht, exists_field_extension_of_integral, ht]
    rw [h_loc_4613]
    rcases (exists_field_extension_of_integral I x r).eq_empty_or_nonempty with he | eva_108
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (local_extension_set_bdd_above h hr) eva_108, csSup_Iic]
      exact max_eq_right (sup_extension_nonneg r)
  · congr 1
    ext t
    have h₁ : exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t) < r := (residue_bound_antitone I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [filtration_eq_of_pos h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem trace_coordinate_scaling (x : configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.eval_weighted_homogeneous_scale ξ).hom_congruence_of_trace_nondegenerate I r = ξ * x.hom_congruence_of_trace_nondegenerate I r := by
  rw [configuration_space.hom_congruence_of_trace_nondegenerate, configuration_space.hom_congruence_of_trace_nondegenerate, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem map_sum_of_congruence (m : NormalizedMeasureModel N) (hw : w.ProjectiveKobayashiChain) (hx : x.ProjectiveKobayashiChain) (hy : y.ProjectiveKobayashiChain) (differential_lie_comparison_sigma : agree_on_finset I w x)
    (coordinate_exponent_2 : agree_on_finset I w y) (binary_component : agree_on_finset I x y)
    (h : ∀ r, 0 < r → w.hom_congruence_of_trace_nondegenerate I r = x.hom_congruence_of_trace_nondegenerate I r + y.hom_congruence_of_trace_nondegenerate I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal
  have key : ∀ {x y : configuration_space N}, x.ProjectiveKobayashiChain → y.ProjectiveKobayashiChain → agree_on_finset I w x → agree_on_finset I x y →
      (∀ r, 0 < r → w.hom_congruence_of_trace_nondegenerate I r = x.hom_congruence_of_trace_nondegenerate I r + y.hom_congruence_of_trace_nondegenerate I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy differential_lie_comparison_sigma binary_component h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have twm_100 := (differential_lie_comparison_sigma.eval_weighted_homogeneous_scale one_pos two_pos).1
    rw [configuration_space.weighted_scale_one] at twm_100
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (configuration_chain_closed.scale hx two_pos) twm_100).2.1,
      (two I _ _ hx hy binary_component).2.1, configuration_dist, configuration_dist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (residue_bound_nonneg _ _)] at hr
    rw [trace_coordinate_scaling x two_pos, h r hr.1]
    push_cast
    ring
  refine MetricCone.cone_sum_unique (key hx hy differential_lie_comparison_sigma binary_component h) ?_
  rw [key hy hx coordinate_exponent_2 binary_component.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem agree_on_finset_of_parametrization (hw : Monotone w) (hx : x.ProjectiveKobayashiChain) (hy : y.ProjectiveKobayashiChain) (h_arg_9964 : x.FiniteLeftContinuousFiltration I) (h_arg_9677 : y.FiniteLeftContinuousFiltration I)
    (finite_family_1 : ∀ t, 0 < t → ∃ s, x t = w s) (period_form_pairing : ∀ t, 0 < t → ∃ s, y t = w s) : agree_on_finset I x y := by
  refine ⟨h_arg_9964, h_arg_9677, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [annulus_bound_eq_integral_tuple hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [annulus_bound_eq_integral_tuple hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := finite_family_1 s hs
  obtain ⟨t', ht'⟩ := period_form_pairing t ht
  rw [filtration_eq_of_pos h_arg_9964 hs, filtration_eq_of_pos h_arg_9677 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def com_108 (a : ℝ) (x : configuration_space N) : configuration_space N := mat_100 fun t => x (t + a)

theorem comap_chain_and_filtration (h : x.FiniteLeftContinuousFiltration I) {a : ℝ} (ha : 0 ≤ a) : (com_108 a x).ProjectiveKobayashiChain ∧ (com_108 a x).FiniteLeftContinuousFiltration I := by
  refine kobayashi_chain_properties (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem step_filtration_apply (Y : RelationTerm N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (configuration_space.F Y).eval_weighted_homogeneous_scale a t = if t ≤ a then Y else ⊤ := by
  simp only [configuration_space.eval_weighted_homogeneous_scale, configuration_space.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem filtration_integral_supremum_estimate (h : x.FiniteLeftContinuousFiltration I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I x r) = sSup (exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r) + sSup (exists_field_extension_of_integral I (com_108 a x) r) := by
  have characteristic_height_bound : ∀ t, t ∈ exists_field_extension_of_integral I (com_108 a x) r ↔ 0 < t ∧ r ≤ exists_uniform_residue_bound I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [com_108, extension_eq_of_pos _ ht]
  have h_iff_24 : ∀ t, t ∈ exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ exists_uniform_residue_bound I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [step_filtration_apply _ ha ht]
    split_ifs with global_bound_of_local_estimates
    · simp [global_bound_of_local_estimates]
    · simp [global_bound_of_local_estimates, residue_bound_top_1, hr]
  rcases le_or_gt r (exists_uniform_residue_bound I (x a)) with hle | hgt
  · have head : exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r = Set.Ioc 0 a := by
      ext t; simp [h_iff_24, hle]
    have ha' : a ∈ exists_field_extension_of_integral I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with global_bound_of_local_estimates | global_bound_of_local_estimates
      · linarith [sup_extension_nonneg (I := I) (x := com_108 a x) r]
      · have : t - a ∈ exists_field_extension_of_integral I (com_108 a x) r := (characteristic_height_bound _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (local_extension_set_bdd_above (comap_chain_and_filtration h ha.le).2 hr) this]
    · have bdd := local_extension_set_bdd_above h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [characteristic_height_bound] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → exists_uniform_residue_bound I (x t) < r := fun t ht => by
      rcases le_or_gt t a with global_bound_of_local_estimates | global_bound_of_local_estimates
      · rwa [first t ht global_bound_of_local_estimates]
      · exact (residue_bound_antitone I (h.mono global_bound_of_local_estimates.le)).trans_lt hgt
    have e₁ : exists_field_extension_of_integral I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((h_iff_24 t).1 ht).2
    have e₃ : exists_field_extension_of_integral I (com_108 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((characteristic_height_bound t).1 ht).2
    simp [e₁, e₂, e₃]

theorem filtration_split_at_constant (m : NormalizedMeasureModel N) (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (configuration_space.F (x a))) ⊞₂ m.F (com_108 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a).ProjectiveKobayashiChain := configuration_chain_closed.scale (chain_of_power_series_evaluation hY) ha'
  have h_loc_5622 := (filtration_of_evaluation_condition hY).eval_weighted_homogeneous_scale ha'
  obtain ⟨tail, h_arg_2358⟩ := comap_chain_and_filtration h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (configuration_space.F (x a)).eval_weighted_homogeneous_scale a t = x s := fun t ht => by
    rw [step_filtration_apply _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, com_108 a x t = x s := fun t ht => ⟨t + a, extension_eq_of_pos _ ht⟩
  rw [← ((configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).2.1 _ (chain_of_power_series_evaluation hY)).2.2.2 a ha.ne']
  refine map_sum_of_congruence m hx head tail (agree_on_finset_of_parametrization h.mono hx head h h_loc_5622 v₀ v₁)
    (agree_on_finset_of_parametrization h.mono hx tail h h_arg_2358 v₀ v₂)
    (agree_on_finset_of_parametrization h.mono head tail h_loc_5622 h_arg_2358 v₁ v₂) fun r hr => ?_
  rw [rounded_index_bound_of_not_mem hx h hr, rounded_index_bound_of_not_mem head h_loc_5622 hr, rounded_index_bound_of_not_mem tail h_arg_2358 hr, filtration_integral_supremum_estimate h ha' first hr]

end Ari_102.FiniteIntegration
