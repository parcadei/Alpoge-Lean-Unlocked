module

public import P.Bounded_M58991
public import P.NormKroneckerEqMul_M07387

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100 Mri_100
namespace Closed_1

structure LatticeSubobjectRepresentation (T : Closed_1) (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  pairing_singleton_eq_integral : paired_integrals_eq_diagonal 𝔏 = 1
  disjoint_average_norm_dist_bounds : 𝔏 →o T.toint_102.Sub Unit
  pure : ∀ S, T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)
  lift_value_eq : ∀ S, T.exi_111 (disjoint_average_norm_dist_bounds S) = val S

namespace LatticeSubobjectRepresentation
variable {T : Closed_1}

theorem origin_mem_unit_family : T.o ∈ T.L Unit := pow_unit_1 T.o ▸ T.mem_valuation_subring_of_is_integral_2 Unit
theorem base_mem_unit : T.o ∈ T.C Unit := T.matrix_card_le Unit origin_mem_unit_family
theorem base_point_val : (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt.1 = T.o := pow_unit_1 T.o
theorem shift_val (r : ℝ) (A : T.L Unit) : (ShiftedValuedLattice.shift r A).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-r) A.1 := by
  rw [T.matrix_family_identity, neg_neg]; rfl
theorem rank_unit_eq_one : ShiftedValuedLattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem point_ext {F G : T.toCommensurableSublatticeFamily.X} (h : F.pt.1 = G.pt.1) : F = G := ProjectiveKobayashiChain.ext (Subtype.ext h)
theorem chart_density_mono {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing A ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing B :=
  (T.toCommensurableSublatticeFamily.chart_density_strict_mono ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem translate_neg_translate_3 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-c) (T.exists_uniform_valuation_bound_of_is_algebraic c A) = A := by
  rw [← matrix_pow_prod_add_single _ _ hA, neg_add_cancel, zero_stage_eq_self hA]
theorem chain_value_eq_inf_sub (F G : T.toCommensurableSublatticeFamily.X) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = T.toCommensurableSublatticeFamily.compact_chart_density_gluing F.pt.1 - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (F.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) := by
  rw [← shift_val]; rfl
theorem chain_value_eq_sup_sub (F G : T.toCommensurableSublatticeFamily.X) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (F.pt.1 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) := by
  rw [← shift_val, ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, Con_101.rel_eq_val_sup_sub]; rfl

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (P : T.LatticeSubobjectRepresentation 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem invariant_family_of_coefficient_bounds (S : 𝔏) : P.disjoint_average_norm_dist_bounds S ∈ T.C Unit := (P.pure S).1
theorem average_distance_le_annihilator_bound (S : 𝔏) : P.disjoint_average_norm_dist_bounds S ≤ T.o := pow_unit_1 T.o ▸ (P.pure S).2.1
theorem image_top_eq_power : P.disjoint_average_norm_dist_bounds ⊤ = T.o := by
  rw [← pow_unit_1 T.o]
  refine (P.pure ⊤).eq_of_le_of_coatom principal_part_basis_pow.1 (P.pure ⊤).2.1 ?_
  rw [principal_part_basis_pow.2, P.lift_value_eq, ← paired_integrals_eq_diagonal, P.pairing_singleton_eq_integral]
  simp
theorem local_image_bot : P.disjoint_average_norm_dist_bounds ⊥ = ⊥ :=
  (bot_basis_and_rank.1.eq_of_le_of_coatom (P.pure ⊥) bot_le (by rw [bot_basis_and_rank.2, P.lift_value_eq, CompleteValuedLattice.val_bot])).symm

def curve_subobject_condition (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β))) n

theorem exists_submodule_of_normalized_gap_basis (hs : FiniteLeftStepFunction s) : ∃ n ∈ T.L Unit, P.curve_subobject_condition s n ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ β, norm_kronecker_eq_mul s β := by
  have e : (fun β => T.exi_111 (P.disjoint_average_norm_dist_bounds (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = norm_kronecker_eq_mul s := by
    funext β
    simp [norm_kronecker_eq_mul, P.lift_value_eq, P.pairing_singleton_eq_integral]
  have anti : Antitone fun β => P.disjoint_average_norm_dist_bounds (s β) := P.disjoint_average_norm_dist_bounds.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, compact_chart_density_gluing⟩ := exists_shifted_subobject_family (fun β => P.pure (s β)) anti (e ▸ hs.integrable_of_polynomial_growth)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, is_lub_of_filtration (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.image_top_eq_power, pow_unit_1]⟩ sup hn, e ▸ compact_chart_density_gluing⟩

variable {P}
theorem curve_subobject_condition.le (h : P.curve_subobject_condition s n) (β : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β)) ≤ n := h.1 (mem_range_self β)
theorem curve_subobject_condition.valuation_subring_le_of_center_le (h : P.curve_subobject_condition s n) {U : T.Sub Unit} (hU : ∀ β, T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem curve_subobject_condition.mem_of_finite_left_step (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.exists_submodule_of_normalized_gap_basis hs
  h'.unique h ▸ hm
theorem curve_subobject_condition.mem_of_curve_subobject (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : n ∈ T.C Unit := T.matrix_card_le Unit (h.mem_of_finite_left_step hs)
theorem curve_subobject_condition.compact_chart_density_gluing (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ β, norm_kronecker_eq_mul s β :=
  let ⟨_, _, h', wed_100⟩ := P.exists_submodule_of_normalized_gap_basis hs
  h'.unique h ▸ wed_100
theorem curve_subobject_condition.mono (h : P.curve_subobject_condition s n) (h' : P.curve_subobject_condition s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.valuation_subring_le_of_center_le fun β => ((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) (P.invariant_family_of_coefficient_bounds _)).2 (P.disjoint_average_norm_dist_bounds.monotone (le β))).trans (h'.le β)

private theorem curve_subobject_condition.translated_subobject_le {c : ℝ} (h : P.curve_subobject_condition (fun β => s (β - c)) n') (h' : P.curve_subobject_condition s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-c) n :=
  h.valuation_subring_le_of_center_le fun β => by
    rw [show -β = -c + -(β - c) by ring, matrix_pow_prod_add_single _ _ (P.invariant_family_of_coefficient_bounds _)]
    exact (transform_le_transform_iff _ (T.iterate_mem_ratio_closure _ _ (P.invariant_family_of_coefficient_bounds _)) hn).2 (h'.le _)

theorem curve_subobject_condition.exists_uniform_valuation_bound_of_is_algebraic (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) (c : ℝ) : P.curve_subobject_condition (fun β => s (β - c)) (T.exists_uniform_valuation_bound_of_is_algebraic (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.exists_submodule_of_normalized_gap_basis (hs.fg_adjoin_and_is_transcendence_basis c)
  have h_lt_825 := T.matrix_card_le Unit hm
  have back : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (- -c) m := curve_subobject_condition.translated_subobject_le (s := fun β => s (β - c)) (by simpa using h) h' h_lt_825
  have := (transform_le_transform_iff (-c) (h.mem_of_curve_subobject hs) (T.iterate_mem_ratio_closure _ _ h_lt_825)).2 back
  rw [neg_neg, translate_neg_translate_3 h_lt_825] at this
  rwa [le_antisymm this (h'.translated_subobject_le h (h.mem_of_curve_subobject hs))]

theorem curve_subobject_condition.ana_100 (h : P.curve_subobject_condition s n) (h' : P.curve_subobject_condition s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.curve_subobject_condition (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β ⊔ s' β)) = T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s' β)) := fun β => by
    rw [← transform_sup _ (P.invariant_family_of_coefficient_bounds _) (P.invariant_family_of_coefficient_bounds _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.disjoint_average_norm_dist_bounds.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.disjoint_average_norm_dist_bounds.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.valuation_subring_le_of_center_le fun β => le_sup_left.trans (hU' β)) (h'.valuation_subring_le_of_center_le fun β => le_sup_right.trans (hU' β))

theorem curve_subobject_condition.cone_condition_of_prime_windows (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : ∃ F : T.toCommensurableSublatticeFamily.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_common_small_range_bound
  refine Closed_1.cone_condition_of_prime_windows (h.mem_of_finite_left_step hs) (φ := R) ⟨?_, h.valuation_subring_le_of_center_le fun β => ?_⟩
  · simpa only [low _ le_rfl, P.image_top_eq_power, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) base_mem_unit).2 (P.average_distance_le_annihilator_bound _)).trans (span_power_bound_antitone_1 (neg_le_neg hβ) base_mem_unit)
    · rw [high β hβ, P.local_image_bot, transform_bot_1]
      exact bot_le

theorem curve_condition_zero_filtration : P.curve_subobject_condition (0 : Mri_100 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [zero_step]
    split_ifs with h
    · rw [P.image_top_eq_power]
      exact T.ackermann_iterate_bound _ (neg_nonneg.2 h) _ base_mem_unit
    · rw [P.local_image_bot, transform_bot_1]
      exact bot_le
  · simpa only [zero_step, le_refl, ite_true, P.image_top_eq_power, neg_zero, zero_stage_eq_self base_mem_unit] using hU (mem_range_self 0)

variable {y y' : Mri_100 𝔏} {F G : T.toCommensurableSublatticeFamily.X}

theorem curve_subobject_condition.annihilator_comparison_bound (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (r : ℝ) : ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r ≤ Mri_100.exists_monic_annihilator_of_commute y y' r := by
  obtain ⟨m, hm, hj, compact_chart_density_gluing⟩ := P.exists_submodule_of_normalized_gap_basis (hy.log_quadratic_bound (hy'.fg_adjoin_and_is_transcendence_basis r))
  have le : m ≤ F.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.exists_uniform_valuation_bound_of_is_algebraic hy' r) fun _ => inf_le_right)
  rw [chain_value_eq_inf_sub, Mri_100.exists_monic_annihilator_of_commute, hy.integral_rel_eq_sub (hy'.fg_adjoin_and_is_transcendence_basis r), ← compact_chart_density_gluing, h.compact_chart_density_gluing hy]
  exact sub_le_sub_left (chart_density_mono hm ((T.L Unit).inf_mem F.pt.2 (transform_mem_of_mem _ G.pt.2)) le) _

theorem curve_subobject_condition.chain_eq_of_comparable_steps (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = Mri_100.exists_monic_annihilator_of_commute y y' r := by
  rw [chain_value_eq_sup_sub, Mri_100.exists_monic_annihilator_of_commute, hy.integral_relative_norm_eq_sub (hy'.fg_adjoin_and_is_transcendence_basis r), (h'.exists_uniform_valuation_bound_of_is_algebraic hy' r).compact_chart_density_gluing (hy'.fg_adjoin_and_is_transcendence_basis r),
    (h.ana_100 (h'.exists_uniform_valuation_bound_of_is_algebraic hy' r) fun _ => cmp _ _).compact_chart_density_gluing (hy.ana_100 (hy'.fg_adjoin_and_is_transcendence_basis r))]

theorem curve_subobject_condition.dist_le_of_approx_minimizers (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) : dist F G ≤ dist y y' := by
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((ProjectiveKobayashiChain.integrable_on_positive_ray F G).add (ProjectiveKobayashiChain.integrable_on_positive_ray G F))
    ((hy.integrable_on_positive_ray hy').add (hy'.integrable_on_positive_ray hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.annihilator_comparison_bound h' hy hy' r) (h'.annihilator_comparison_bound h hy' hy r)

theorem curve_subobject_condition.galois_family_estimate (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral, h.chain_eq_of_comparable_steps h' hy hy' cmp, h'.chain_eq_of_comparable_steps h hy' hy fun a b => (cmp b a).symm]

theorem curve_subobject_condition.dist_origin_eq_integral (h : P.curve_subobject_condition y.step F.pt.1) (hy : FiniteLeftStepFunction y.step) : dist F ProjectiveKobayashiChain.o = isi_100 y := by
  refine h.galois_family_estimate (base_point_val (T := T) ▸ curve_condition_zero_filtration) hy bounded_filtration_zero.concatenate_intervals fun a b => ?_
  rw [zero_step]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem exists_filtration_point : ∃ filtration_point : Mri_100 𝔏 → T.toCommensurableSublatticeFamily.X, Continuous filtration_point ∧
    ∀ y : Mri_100 𝔏, (range y.step).Finite → P.curve_subobject_condition y.step (filtration_point y).pt.1 := by
  have ex : ∀ y : {y : Mri_100 𝔏 | (range y.step).Finite}, ∃ F : T.toCommensurableSublatticeFamily.X, P.curve_subobject_condition y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.exists_submodule_of_normalized_gap_basis (finite_left_step_of_finite_range y.2)
    obtain ⟨F, rfl⟩ := hn.cone_condition_of_prime_windows (finite_left_step_of_finite_range y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have exists_eval_growth_lipschitz : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).dist_le_of_approx_minimizers (hf y') (finite_left_step_of_finite_range y.2) (finite_left_step_of_finite_range y'.2)
  refine ⟨dense_finite_range_steps.extend f,
    (dense_finite_range_steps.uniformContinuous_extend exists_eval_growth_lipschitz.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dense_finite_range_steps.extend_eq exists_eval_growth_lipschitz.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end LatticeSubobjectRepresentation
end Closed_1
end Ari_102
