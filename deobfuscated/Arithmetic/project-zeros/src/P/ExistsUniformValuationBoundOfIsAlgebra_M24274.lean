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

theorem origin_mem_unit_family : T.o ∈ T.L Unit := by simpa only [pow_unit_1] using T.mem_valuation_subring_of_is_integral_2 Unit
theorem base_mem_unit : T.o ∈ T.C Unit := T.matrix_card_le Unit origin_mem_unit_family
theorem base_point_val : (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt.1 = T.o := pow_unit_1 T.o
theorem shift_val (r : ℝ) (A : T.L Unit) : (ShiftedValuedLattice.shift r A).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-r) A.1 := by
  rw [T.matrix_family_identity, neg_neg]; rfl
theorem rank_unit_eq_one : ShiftedValuedLattice.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem point_ext {F G : T.toCommensurableSublatticeFamily.X} (h : F.pt.1 = G.pt.1) : F = G := ProjectiveKobayashiChain.ext (Subtype.ext h)
theorem chart_density_mono {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing A ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing B := Con_101.val_mono (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem translate_neg_translate_3 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-c) (T.exists_uniform_valuation_bound_of_is_algebraic c A) = A := by
  rw [← matrix_pow_prod_add_single _ _ hA, neg_add_cancel, zero_stage_eq_self hA]
theorem chain_value_eq_inf_sub (F G : T.toCommensurableSublatticeFamily.X) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = T.toCommensurableSublatticeFamily.compact_chart_density_gluing F.pt.1 - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (F.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) := by
  rw [ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, Con_101.rel, ← shift_val]; rfl
theorem chain_value_eq_sup_sub (F G : T.toCommensurableSublatticeFamily.X) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (F.pt.1 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1) := by
  rw [ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, Con_101.rel_eq_val_sup_sub, ← shift_val]; rfl

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (P : T.LatticeSubobjectRepresentation 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem invariant_family_of_coefficient_bounds (S : 𝔏) : P.disjoint_average_norm_dist_bounds S ∈ T.C Unit := (P.pure S).1
theorem average_distance_le_annihilator_bound (S : 𝔏) : P.disjoint_average_norm_dist_bounds S ≤ T.o := pow_unit_1 T.o ▸ (P.pure S).2.1
theorem image_top_eq_power : P.disjoint_average_norm_dist_bounds ⊤ = T.o := by
  have h := principal_part_basis_pow (T := T) (ι := Unit)
  rw [← pow_unit_1 T.o]
  refine PrincipalPartBasis.eq_of_le_of_coatom (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.lift_value_eq, show val (⊤ : 𝔏) = paired_integrals_eq_diagonal 𝔏 from rfl, P.pairing_singleton_eq_integral]; simp
theorem local_image_bot : P.disjoint_average_norm_dist_bounds ⊥ = ⊥ :=
  (PrincipalPartBasis.eq_of_le_of_coatom (bot_basis_and_rank (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.lift_value_eq, CompleteValuedLattice.val_bot, (bot_basis_and_rank (T := T) (ι := Unit)).2])).symm

def curve_subobject_condition (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β))) n

theorem exists_submodule_of_normalized_gap_basis (hs : FiniteLeftStepFunction s) : ∃ n ∈ T.L Unit, P.curve_subobject_condition s n ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ β, norm_kronecker_eq_mul s β := by
  have e : ∀ b, (T.exi_111 (P.disjoint_average_norm_dist_bounds (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = norm_kronecker_eq_mul s b := fun b => by
    rw [P.lift_value_eq, norm_kronecker_eq_mul, Fintype.card_unit, Nat.cast_one, ← P.pairing_singleton_eq_integral]
  have anti : Antitone fun b => P.disjoint_average_norm_dist_bounds (s b) := P.disjoint_average_norm_dist_bounds.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, wed_100⟩ := exists_shifted_subobject_family (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_of_polynomial_growth)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, is_lub_of_filtration (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.disjoint_average_norm_dist_bounds ha).trans (P.image_top_eq_power.trans (pow_unit_1 T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using wed_100

variable {P}
theorem curve_subobject_condition.le (h : P.curve_subobject_condition s n) (β : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β)) ≤ n := h.1 (mem_range_self β)
theorem curve_subobject_condition.valuation_subring_le_of_center_le (h : P.curve_subobject_condition s n) {U : T.Sub Unit} (hU : ∀ β, T.exists_uniform_valuation_bound_of_is_algebraic (-β) (P.disjoint_average_norm_dist_bounds (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem curve_subobject_condition.mem_of_finite_left_step (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.exists_submodule_of_normalized_gap_basis hs
  rwa [IsLUB.unique h hj]
theorem curve_subobject_condition.mem_of_curve_subobject (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : n ∈ T.C Unit := T.matrix_card_le _ (h.mem_of_finite_left_step hs)
theorem curve_subobject_condition.compact_chart_density_gluing (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ β, norm_kronecker_eq_mul s β := by
  obtain ⟨m, -, hj, wed_100⟩ := P.exists_submodule_of_normalized_gap_basis hs
  rwa [IsLUB.unique h hj]
theorem curve_subobject_condition.mono (h : P.curve_subobject_condition s n) (h' : P.curve_subobject_condition s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.valuation_subring_le_of_center_le fun β => ((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) (P.invariant_family_of_coefficient_bounds _)).2 (P.disjoint_average_norm_dist_bounds.monotone (le β))).trans (h'.le β)

theorem curve_subobject_condition.exists_uniform_valuation_bound_of_is_algebraic (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) (c : ℝ) : P.curve_subobject_condition (fun β => s (β - c)) (T.exists_uniform_valuation_bound_of_is_algebraic (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.exists_submodule_of_normalized_gap_basis (hs.fg_adjoin_and_is_transcendence_basis c)
  have hn := h.mem_of_curve_subobject hs
  have h_lt_825 := hm.mem_of_curve_subobject (hs.fg_adjoin_and_is_transcendence_basis c)
  suffices e : m = T.exists_uniform_valuation_bound_of_is_algebraic (-c) n by rwa [← e]
  refine le_antisymm (hm.valuation_subring_le_of_center_le fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, matrix_pow_prod_add_single _ _ (P.invariant_family_of_coefficient_bounds _)]
    exact (transform_le_transform_iff _ (T.iterate_mem_ratio_closure _ _ (P.invariant_family_of_coefficient_bounds _)) hn).2 (h.le _)
  · have : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic c m := h.valuation_subring_le_of_center_le fun β => by
      have := (transform_le_transform_iff c (T.iterate_mem_ratio_closure _ _ (P.invariant_family_of_coefficient_bounds _)) h_lt_825).2 (hm.le (β + c))
      rwa [← matrix_pow_prod_add_single _ _ (P.invariant_family_of_coefficient_bounds _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((transform_le_transform_iff _ hn (T.iterate_mem_ratio_closure _ _ h_lt_825)).2 this).trans_eq (translate_neg_translate_3 h_lt_825 c)

theorem curve_subobject_condition.ana_100 (h : P.curve_subobject_condition s n) (h' : P.curve_subobject_condition s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.curve_subobject_condition (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (transform_le_transform_iff (-β) (P.invariant_family_of_coefficient_bounds a) (P.invariant_family_of_coefficient_bounds b)).2 (P.disjoint_average_norm_dist_bounds.monotone e)
    exact sup_le (h.valuation_subring_le_of_center_le fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.valuation_subring_le_of_center_le fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem curve_subobject_condition.cone_condition_of_prime_windows (h : P.curve_subobject_condition s n) (hs : FiniteLeftStepFunction s) : ∃ F : T.toCommensurableSublatticeFamily.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_common_small_range_bound
  refine Closed_1.cone_condition_of_prime_windows (h.mem_of_finite_left_step hs) (φ := R) ⟨?_, h.valuation_subring_le_of_center_le fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.image_top_eq_power] at this
  · rcases le_total β R with hβ | hβ
    · exact ((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) base_mem_unit).2 (P.average_distance_le_annihilator_bound _)).trans
        (span_power_bound_antitone_1 (neg_le_neg hβ) base_mem_unit)
    · rw [high _ hβ, P.local_image_bot, transform_bot_1]; exact bot_le

theorem curve_condition_zero_filtration : P.curve_subobject_condition (0 : Mri_100 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [zero_step]
    split_ifs with hβ
    · rw [P.image_top_eq_power]; exact T.ackermann_iterate_bound _ (neg_nonneg.2 hβ) _ base_mem_unit
    · rw [P.local_image_bot, transform_bot_1]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [zero_step, le_refl, ↓reduceIte, P.image_top_eq_power, neg_zero, zero_stage_eq_self base_mem_unit] using this

variable {y y' : Mri_100 𝔏} {F G : T.toCommensurableSublatticeFamily.X}

theorem curve_subobject_condition.annihilator_comparison_bound (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (r : ℝ) : ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r ≤ Mri_100.exists_monic_annihilator_of_commute y y' r := by
  have hm := h'.exists_uniform_valuation_bound_of_is_algebraic hy' r
  obtain ⟨k, hk, hj, wed_100⟩ := P.exists_submodule_of_normalized_gap_basis (hy.log_quadratic_bound (hy'.fg_adjoin_and_is_transcendence_basis r))
  have le : k ≤ F.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := chart_density_mono hk ((T.L Unit).inf_mem F.pt.2 (transform_mem_of_mem _ G.pt.2)) le
  rw [chain_value_eq_inf_sub, h.compact_chart_density_gluing hy, Mri_100.exists_monic_annihilator_of_commute, hy.integral_rel_eq_sub (hy'.fg_adjoin_and_is_transcendence_basis r)]
  linarith

theorem curve_subobject_condition.chain_eq_of_comparable_steps (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = Mri_100.exists_monic_annihilator_of_commute y y' r := by
  have hm := h'.exists_uniform_valuation_bound_of_is_algebraic hy' r
  have hsup := h.ana_100 hm fun β => cmp β (β - r)
  rw [chain_value_eq_sup_sub, hsup.compact_chart_density_gluing (hy.ana_100 (hy'.fg_adjoin_and_is_transcendence_basis r)), hm.compact_chart_density_gluing (hy'.fg_adjoin_and_is_transcendence_basis r), Mri_100.exists_monic_annihilator_of_commute,
    hy.integral_relative_norm_eq_sub (hy'.fg_adjoin_and_is_transcendence_basis r)]

theorem curve_subobject_condition.dist_le_of_approx_minimizers (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) : dist F G ≤ dist y y' := by
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((ProjectiveKobayashiChain.integrable_on_positive_ray F G).add (ProjectiveKobayashiChain.integrable_on_positive_ray G F)) ((hy.integrable_on_positive_ray hy').add
    (hy'.integrable_on_positive_ray hy)) fun r => add_le_add (h.annihilator_comparison_bound h' hy hy' r) (h'.annihilator_comparison_bound h hy' hy r)) zero_le_two)

theorem curve_subobject_condition.galois_family_estimate (h : P.curve_subobject_condition y.step F.pt.1) (h' : P.curve_subobject_condition y'.step G.pt.1) (hy : FiniteLeftStepFunction y.step)
    (hy' : FiniteLeftStepFunction y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral]
  simp only [h.chain_eq_of_comparable_steps h' hy hy' cmp, h'.chain_eq_of_comparable_steps h hy' hy fun a b => (cmp b a).symm]

theorem curve_subobject_condition.dist_origin_eq_integral (h : P.curve_subobject_condition y.step F.pt.1) (hy : FiniteLeftStepFunction y.step) : dist F ProjectiveKobayashiChain.o = isi_100 y := by
  have h0 : P.curve_subobject_condition (0 : Mri_100 𝔏).step (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt.1 := by rw [base_point_val]; exact curve_condition_zero_filtration
  exact h.galois_family_estimate h0 hy bounded_filtration_zero.concatenate_intervals fun a b => by rw [zero_step]; split_ifs <;> simp

variable (P) in
theorem exists_filtration_point : ∃ filtration_point : Mri_100 𝔏 → T.toCommensurableSublatticeFamily.X, Continuous filtration_point ∧
    ∀ y : Mri_100 𝔏, (range y.step).Finite → P.curve_subobject_condition y.step (filtration_point y).pt.1 := by
  let S := {y : Mri_100 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toCommensurableSublatticeFamily.X, P.curve_subobject_condition y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.exists_submodule_of_normalized_gap_basis (finite_left_step_of_finite_range y.2)
    obtain ⟨F, hF⟩ := hn.cone_condition_of_prime_windows (finite_left_step_of_finite_range y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have exists_eval_growth_lipschitz : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).dist_le_of_approx_minimizers (hf y') (finite_left_step_of_finite_range y.2) (finite_left_step_of_finite_range y'.2)
  have small_range_measure_transfer := isUniformInducing_val S
  have bounded_complexity_of_uniform_implication : DenseRange ((↑) : S → Mri_100 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact dense_finite_range_steps
  refine ⟨(small_range_measure_transfer.isDenseInducing bounded_complexity_of_uniform_implication).extend f,
    (uniformContinuous_uniformly_extend small_range_measure_transfer bounded_complexity_of_uniform_implication exists_eval_growth_lipschitz.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind small_range_measure_transfer bounded_complexity_of_uniform_implication exists_eval_growth_lipschitz.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toCommensurableSublatticeFamily.X => P.curve_subobject_condition y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end LatticeSubobjectRepresentation
end Closed_1
end Ari_102
