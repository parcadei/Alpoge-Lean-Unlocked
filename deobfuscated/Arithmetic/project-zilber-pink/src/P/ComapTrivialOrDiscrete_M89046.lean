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
theorem filtration_eq_of_pos (h : x.FiniteLeftContinuousFiltration I) {t : ℝ} (ht : 0 < t) : x.relative_differential_annulus_bound I t = x t := by
  rw [configuration_space.relative_differential_annulus_bound]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem annulus_bound_eq_integral_tuple (hx : x.ProjectiveKobayashiChain) {t : ℝ} (ht : t ≤ 0) : x.relative_differential_annulus_bound I t = exists_integral_tuple_of_valuation_bound I := by
  rw [configuration_space.relative_differential_annulus_bound, hx.2 t ht, bot_sup_eq]

theorem exceptional_inf_eq_bot (I : Finset N) : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [coefficient_order_condition.invariant_pair_approximation_iff.1 e.1 n hn, coefficient_order_condition.uniform_criterion_iff_congruent.1 e.2 n hn]

def mat_100 (φ : ℝ → RelationTerm N) : configuration_space N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem extension_eq_of_pos (φ : ℝ → RelationTerm N) {t : ℝ} (ht : 0 < t) : mat_100 φ t = φ t := by simp [mat_100, ht.not_ge]

theorem kobayashi_chain_properties {φ : ℝ → RelationTerm N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).power_series_evaluation_condition I) : (mat_100 φ).ProjectiveKobayashiChain ∧ (mat_100 φ).FiniteLeftContinuousFiltration I := by
  have neg : ∀ t, t ≤ 0 → mat_100 φ t = ⊥ := fun t ht => by simp [mat_100, ht]
  obtain ⟨T, hT⟩ := high
  have on : (mat_100 φ).FiniteLeftContinuousFiltration I :=
    { mono := fun s t hst => by
        unfold mat_100
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold mat_100
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [extension_eq_of_pos φ (by linarith [hs.1, min_le_right ε t]), extension_eq_of_pos φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [extension_eq_of_pos φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [extension_eq_of_pos φ ht]; exact pos t ht
      neg := fun t ht => by rw [configuration_space.relative_differential_annulus_bound, neg t ht, bot_sup_eq, exceptional_inf_eq_bot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def exists_field_extension_of_integral (I : Finset N) (x : configuration_space N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ exists_uniform_residue_bound I (x t)}

private theorem integral_iff_prime_contraction_eq {r t : ℝ} : t ∈ exists_field_extension_of_integral I x r ↔ 0 < t ∧ r ≤ exists_uniform_residue_bound I (x t) := Iff.rfl

theorem parameter_le_threshold (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ exists_field_extension_of_integral I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (integral_iff_prime_contraction_eq.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), residue_bound_top_1] at this
  linarith

theorem local_extension_set_bdd_above (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : 0 < r) : BddAbove (exists_field_extension_of_integral I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => parameter_le_threshold h.mono hT hr ht⟩

theorem sup_extension_nonneg (r : ℝ) : 0 ≤ sSup (exists_field_extension_of_integral I x r) :=
  Real.sSup_nonneg fun _ ht => (integral_iff_prime_contraction_eq.1 ht).1.le

theorem rounded_index_bound_of_not_mem (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : 0 < r) : x.hom_congruence_of_trace_nondegenerate I r = sSup (exists_field_extension_of_integral I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t) ↔ t ∈ exists_field_extension_of_integral I x r) := fun t ht => by
    simp [integral_iff_prime_contraction_eq, filtration_eq_of_pos h ht, ht]
  have ub : ∀ t, r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t) → t ≤ sSup (exists_field_extension_of_integral I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (sup_extension_nonneg r)) fun h0 => le_csSup (local_extension_set_bdd_above h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)} := by
    by_cases e : r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [annulus_bound_eq_integral_tuple hx le_rfl, ← annulus_bound_eq_integral_tuple (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (sup_extension_nonneg r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (integral_iff_prime_contraction_eq.1 ht).1).2 ht)) zero)

theorem trace_coordinate_scaling (x : configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.eval_weighted_homogeneous_scale ξ).hom_congruence_of_trace_nondegenerate I r = ξ * x.hom_congruence_of_trace_nondegenerate I r := by
  show sSup {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I (t / ξ))} = ξ * sSup {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem map_sum_of_congruence (m : NormalizedMeasureModel N) (hw : w.ProjectiveKobayashiChain) (hx : x.ProjectiveKobayashiChain) (hy : y.ProjectiveKobayashiChain) (differential_lie_comparison_sigma : agree_on_finset I w x)
    (coordinate_exponent_2 : agree_on_finset I w y) (binary_component : agree_on_finset I x y)
    (h : ∀ r, 0 < r → w.hom_congruence_of_trace_nondegenerate I r = x.hom_congruence_of_trace_nondegenerate I r + y.hom_congruence_of_trace_nondegenerate I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal
  have exists_equal_valuation_of_sum_eq_zero : ∀ z : configuration_space N, z.ProjectiveKobayashiChain → agree_on_finset I w z →
      (∀ r, 0 < r → (w.hom_congruence_of_trace_nondegenerate I r - 2 * z.hom_congruence_of_trace_nondegenerate I r) ^ 2 = (x.hom_congruence_of_trace_nondegenerate I r - y.hom_congruence_of_trace_nondegenerate I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy binary_component).2.1, (pair I w (z.eval_weighted_homogeneous_scale ((2 : ℝ≥0) : ℝ)) hw
      (configuration_chain_closed.scale hz (by norm_num)) ⟨wz.1, wz.2.1.eval_weighted_homogeneous_scale (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold configuration_space.configuration_dist
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (residue_bound_nonneg I _)] at hr
    show (w.hom_congruence_of_trace_nondegenerate I r - (z.eval_weighted_homogeneous_scale ((2 : ℝ≥0) : ℝ)).hom_congruence_of_trace_nondegenerate I r) ^ 2 = (x.hom_congruence_of_trace_nondegenerate I r - y.hom_congruence_of_trace_nondegenerate I r) ^ 2
    rw [trace_coordinate_scaling z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact cone_sum_unique (exists_equal_valuation_of_sum_eq_zero x hx differential_lie_comparison_sigma fun r hr => by rw [h r hr]; ring)
    (exists_equal_valuation_of_sum_eq_zero y hy coordinate_exponent_2 fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem agree_on_finset_of_parametrization (hw : Monotone w) (hx : x.ProjectiveKobayashiChain) (hy : y.ProjectiveKobayashiChain) (h_arg_9964 : x.FiniteLeftContinuousFiltration I) (h_arg_9677 : y.FiniteLeftContinuousFiltration I)
    (finite_family_1 : ∀ t, 0 < t → ∃ s, x t = w s) (period_form_pairing : ∀ t, 0 < t → ∃ s, y t = w s) : agree_on_finset I x y := by
  refine ⟨h_arg_9964, h_arg_9677, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [annulus_bound_eq_integral_tuple hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [annulus_bound_eq_integral_tuple hy ht]; exact le_sup_right
  obtain ⟨a, complex_linear_part_basis⟩ := finite_family_1 s hs
  obtain ⟨b, antilinear_part_eq⟩ := period_form_pairing t ht
  rw [filtration_eq_of_pos h_arg_9964 hs, filtration_eq_of_pos h_arg_9677 ht, complex_linear_part_basis, antilinear_part_eq]
  exact (le_total a b).imp (hw ·) (hw ·)

def com_108 (a : ℝ) (x : configuration_space N) : configuration_space N := mat_100 fun t => x (t + a)

theorem comap_chain_and_filtration (h : x.FiniteLeftContinuousFiltration I) {a : ℝ} (ha : 0 ≤ a) : (com_108 a x).ProjectiveKobayashiChain ∧ (com_108 a x).FiniteLeftContinuousFiltration I := by
  obtain ⟨T, hT⟩ := h.high
  refine kobayashi_chain_properties (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem step_filtration_apply (Y : RelationTerm N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (configuration_space.F Y).eval_weighted_homogeneous_scale a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem filtration_integral_supremum_estimate (h : x.FiniteLeftContinuousFiltration I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I x r) = sSup (exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r) + sSup (exists_field_extension_of_integral I (com_108 a x) r) := by
  have h_iff_11 : ∀ t, t ∈ exists_field_extension_of_integral I (com_108 a x) r ↔ 0 < t ∧ r ≤ exists_uniform_residue_bound I (x (t + a)) := fun t =>
    integral_iff_prime_contraction_eq.trans (and_congr_right fun ht => by simp [com_108, extension_eq_of_pos _ ht])
  have modulus_error_estimate : ∀ t, t ∈ exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ exists_uniform_residue_bound I (x a) :=
    fun t => by
    rw [integral_iff_prime_contraction_eq]
    by_cases ht : 0 < t
    · rw [step_filtration_apply _ ha ht]
      split_ifs with global_bound_of_local_estimates <;> simp [ht, global_bound_of_local_estimates, residue_bound_top_1, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → exists_uniform_residue_bound I (x t) ≤ exists_uniform_residue_bound I (x a) := fun t ht => by
    rcases le_total t a with global_bound_of_local_estimates | global_bound_of_local_estimates
    · rw [first t ht global_bound_of_local_estimates]
    · exact residue_bound_antitone I (h.mono global_bound_of_local_estimates)
  by_cases hY : r ≤ exists_uniform_residue_bound I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ exists_uniform_residue_bound I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (exists_field_extension_of_integral I x r) fun t ht => (integral_iff_prime_contraction_eq.1 ht).2.trans (low t (integral_iff_prime_contraction_eq.1 ht).1),
      none _ fun t ht => ((modulus_error_estimate t).1 ht).2,
      none _ fun t ht => ((h_iff_11 t).1 ht).2.trans (low _ (by linarith [((h_iff_11 t).1 ht).1])), add_zero]
  rw [show exists_field_extension_of_integral I ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a) r = Set.Ioc 0 a from
    Set.ext fun t => (modulus_error_estimate t).trans (and_iff_left hY), csSup_Ioc ha]
  have target_mem_of_evaluation : ∀ t, 0 < t → t ≤ a → t ∈ exists_field_extension_of_integral I x r := fun t ht global_bound_of_local_estimates => ⟨ht, by rwa [first t ht global_bound_of_local_estimates]⟩
  have shift : ∀ t, a < t → t ∈ exists_field_extension_of_integral I x r → t - a ∈ exists_field_extension_of_integral I (com_108 a x) r := fun t global_bound_of_local_estimates ht =>
    (h_iff_11 _).2 ⟨by linarith, by simpa using (integral_iff_prime_contraction_eq.1 ht).2⟩
  have h_loc_3476 := local_extension_set_bdd_above h hr
  have integral_mem_local_ring := le_csSup h_loc_3476 (target_mem_of_evaluation a ha le_rfl)
  have nn := sup_extension_nonneg (I := I) (x := com_108 a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with global_bound_of_local_estimates | global_bound_of_local_estimates
    · linarith
    · linarith [le_csSup (local_extension_set_bdd_above (comap_chain_and_filtration h ha.le).2 hr) (shift t global_bound_of_local_estimates ht)]
  have : sSup (exists_field_extension_of_integral I (com_108 a x) r) ≤ sSup (exists_field_extension_of_integral I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (h_iff_11 c).1 hc
    linarith [le_csSup h_loc_3476 (show c + a ∈ exists_field_extension_of_integral I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem filtration_split_at_constant (m : NormalizedMeasureModel N) (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (configuration_space.F (x a))) ⊞₂ m.F (com_108 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : RelationTerm.power_series_evaluation_condition (x a) I := h.pos a ha'
  have step : ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a).ProjectiveKobayashiChain := configuration_chain_closed.scale (chain_of_power_series_evaluation hY) ha'
  have h_loc_20623 : ((configuration_space.F (x a)).eval_weighted_homogeneous_scale a).FiniteLeftContinuousFiltration I := (filtration_of_evaluation_condition hY).eval_weighted_homogeneous_scale ha'
  obtain ⟨h_arg_5926, h_arg_11711⟩ := comap_chain_and_filtration h ha'.le
  obtain ⟨-, facts, -⟩ := configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal
  obtain ⟨T, hT⟩ := h.high
  have h_exists_171 : ∀ t, 0 < t → ∃ s, (configuration_space.F (x a)).eval_weighted_homogeneous_scale a t = x s := fun t ht => by
    rw [step_filtration_apply _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have h_exists_90 : ∀ t, 0 < t → ∃ s, com_108 a x t = x s := fun t ht => ⟨t + a, extension_eq_of_pos _ ht⟩
  rw [← (facts _ (chain_of_power_series_evaluation hY)).2.2.2 a ha.ne']
  refine map_sum_of_congruence m hx step h_arg_5926
    (agree_on_finset_of_parametrization h.mono hx step h h_loc_20623 (fun t _ => ⟨t, rfl⟩) h_exists_171)
    (agree_on_finset_of_parametrization h.mono hx h_arg_5926 h h_arg_11711 (fun t _ => ⟨t, rfl⟩) h_exists_90)
    (agree_on_finset_of_parametrization h.mono step h_arg_5926 h_loc_20623 h_arg_11711 h_exists_171 h_exists_90) fun r hr => ?_
  rw [rounded_index_bound_of_not_mem hx h hr, rounded_index_bound_of_not_mem step h_loc_20623 hr, rounded_index_bound_of_not_mem h_arg_5926 h_arg_11711 hr]
  exact filtration_integral_supremum_estimate h ha' first hr

end Ari_102.FiniteIntegration
