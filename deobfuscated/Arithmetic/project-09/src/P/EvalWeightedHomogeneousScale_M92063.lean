module

public import P.EvalWeightedHomogeneousScale_M73749
import P.FrameVanishingAndIndependence_M33230
import P.ExistsUniformTraceBound_M64137

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

namespace configuration_space
open FiniteSumIntegration_1
variable {I I' : Finset N} {x x' y : configuration_space N}
theorem agree_on_finset.symm (h : agree_on_finset I x x') : agree_on_finset I x' x := agree_on_finset_symm h
theorem FiniteLeftContinuousFiltration.weighted_evaluation_set_inclusion (h : x.FiniteLeftContinuousFiltration I) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    agree_on_finset I (x.eval_weighted_homogeneous_scale ξ) (x.eval_weighted_homogeneous_scale coordinate_values) :=
  ⟨h.eval_weighted_homogeneous_scale hξ, h.eval_weighted_homogeneous_scale h_loc_11991, fun _ _ => (agree_on_finset_refl h).2.2 _ _⟩
theorem FiniteLeftContinuousFiltration.filtration_agrees_on_finset (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x exists_bounded_local_ideal_expansion :=
  ⟨h, empty_configuration_filtration, fun s t => step_bound_formula (I := I) t ▸ conditional_bound_comparable (configuration_eval_condition x I s) _⟩
theorem agree_on_finset.lift' (h : agree_on_finset I x x') {ϱ h_loc_11591 : ℝ} (h_loc_1054 : 0 ≤ ϱ) (h_loc_5433 : 0 ≤ h_loc_11591) :
    agree_on_finset I (x.lift ϱ I) (x'.lift h_loc_11591 I) :=
  ⟨h.1.lift h_loc_1054, h.2.1.lift h_loc_5433, fun s t => by rw [annulus_bound_eq_shift, annulus_bound_eq_shift]; exact h.2.2 _ _⟩
theorem FiniteLeftContinuousFiltration.exists_agreeing_integral_tuple (h : x.FiniteLeftContinuousFiltration I) {ϱ h_loc_11591 : ℝ} (h_loc_1054 : 0 ≤ ϱ) (h_loc_5433 : 0 ≤ h_loc_11591) :
    agree_on_finset I (x.lift ϱ I) (x.lift h_loc_11591 I) ∧ agree_on_finset I (x.lift ϱ I) (F (exists_integral_tuple_of_valuation_bound I)) ∧
      agree_on_finset I x (finite_family_element ⊤ I) :=
  ⟨(agree_on_finset_refl h).lift' h_loc_1054 h_loc_5433,
    ⟨h.lift h_loc_1054, filtration_of_evaluation_condition le_rfl, fun s t => annulus_bound_eq_ite (I := I) t ▸ conditional_bound_comparable (configuration_eval_condition _ I s) _⟩,
    ⟨h, finite_filtration_of_relation le_top, fun s t => annulus_filtration_eq_threshold (I := I) t ▸ conditional_bound_comparable (configuration_eval_condition x I s) _⟩⟩
theorem agree_on_finset.lift (h : agree_on_finset I x x') {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    agree_on_finset I (x.lift ϱ I) (x'.lift ϱ I) ∧ configuration_dist I (x.lift ϱ I) (x'.lift ϱ I) = configuration_dist I x x' := by
  refine ⟨h.lift' h_loc_1054 h_loc_1054, congrArg Real.sqrt (FiniteSumIntegration_1.integral_bound_of_pointwise fun r hr => ?_)⟩
  rw [trace_congruence_translate h.1 ϱ hr, trace_congruence_translate h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem scaled_pairing_identity (x x' : configuration_space N) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    pairing_eq_weighted_sum I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) = ξ * coordinate_values * pairing_eq_weighted_sum I x x' := by
  simp only [pairing_eq_weighted_sum, trace_coordinate_scaling _ hξ, trace_coordinate_scaling _ h_loc_11991, mul_mul_mul_comm ξ _ coordinate_values,
    intervalIntegral.integral_const_mul]
theorem agree_on_finset.eval_weighted_homogeneous_scale (h : agree_on_finset I x x') {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    agree_on_finset I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) ∧ pairing_eq_weighted_sum I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) = ξ * coordinate_values * pairing_eq_weighted_sum I x x' :=
  ⟨⟨h.1.eval_weighted_homogeneous_scale hξ, h.2.1.eval_weighted_homogeneous_scale h_loc_11991, fun _ _ => h.2.2 _ _⟩, scaled_pairing_identity x x' hξ h_loc_11991⟩
theorem exists_pairing_realization {Y Y' : RelationTerm N} (h : Y.power_series_evaluation_condition I) (le : Y ≤ Y') :
    agree_on_finset I (F Y) (F Y') ∧ pairing_eq_weighted_sum I (F Y) (F Y') = exists_uniform_residue_bound I Y' := by
  have h' : Y'.power_series_evaluation_condition I := h.trans le
  refine ⟨⟨filtration_of_evaluation_condition h, filtration_of_evaluation_condition h', fun s t => ?_⟩, pairing_eq_residue_bound_of_le h le⟩
  rw [annulus_bound_eq_piecewise h, annulus_bound_eq_piecewise h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem pairing_independent_of_finset (h : agree_on_finset I x x') (h' : agree_on_finset I' x x') : pairing_eq_weighted_sum I x x' = pairing_eq_weighted_sum I' x x' :=
  (pairing_eq_of_agree_on_finset (h.1.intertwining_of_right_inverse h'.1) (h.2.1.intertwining_of_right_inverse h'.2.1) Finset.inter_subset_left h).trans
    (pairing_eq_of_agree_on_finset (h.1.intertwining_of_right_inverse h'.1) (h.2.1.intertwining_of_right_inverse h'.2.1) Finset.inter_subset_right h').symm
theorem weighted_pairing_comm_1 (I : Finset N) (x x' : configuration_space N) : pairing_eq_weighted_sum I x x' = pairing_eq_weighted_sum I x' x := by
  simp only [pairing_eq_weighted_sum, mul_comm]
theorem dist_sq_eq_pairing_1 (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    configuration_dist I x x' ^ 2 = pairing_eq_weighted_sum I x x + pairing_eq_weighted_sum I x' x' - 2 * pairing_eq_weighted_sum I x x' := by
  have := (antitone_data_of_finite_filtration h).integral_sq_sub_eq (antitone_data_of_finite_filtration h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [configuration_dist, Real.sq_sqrt (intervalIntegral.integral_nonneg (residue_bound_nonneg _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem pairing_cauchy_schwarz (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    pairing_eq_weighted_sum I x x' ^ 2 ≤ pairing_eq_weighted_sum I x x * pairing_eq_weighted_sum I x' x' := (antitone_data_of_finite_filtration h).integral_profile_cauchy_schwarz (antitone_data_of_finite_filtration h')
set_option linter.unusedVariables false in
theorem translated_configuration_pairing (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    pairing_eq_weighted_sum I (x.lift ϱ I) x' = ϱ * pairing_eq_weighted_sum I (F (exists_integral_tuple_of_valuation_bound I)) x' + pairing_eq_weighted_sum I x x' := by
  have top := ((antitone_data_of_finite_filtration (filtration_of_evaluation_condition (I := I) le_rfl)).interval_integrable_mul_continuous (antitone_data_of_finite_filtration h')).const_mul ϱ
  have pair := (antitone_data_of_finite_filtration h).interval_integrable_mul_continuous (antitone_data_of_finite_filtration h')
  simp only [← trace_integral_profile] at top pair
  rw [pairing_eq_weighted_sum, pairing_eq_weighted_sum, pairing_eq_weighted_sum, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine FiniteSumIntegration_1.integral_bound_of_pointwise fun r hr => ?_
  rw [trace_congruence_translate h ϱ hr, congruence_coordinate_eq annulus_bound_eq_ite hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem pairing_eq_neg (h : x.FiniteLeftContinuousFiltration I) : pairing_eq_weighted_sum I (finite_family_element ⊤ I) x = -pairing_eq_weighted_sum I (F (exists_integral_tuple_of_valuation_bound I)) x := by
  rw [pairing_eq_weighted_sum, pairing_eq_weighted_sum, ← intervalIntegral.integral_neg]
  refine FiniteSumIntegration_1.integral_bound_of_pointwise fun r hr => ?_
  rw [congruence_coordinate_eq annulus_filtration_eq_threshold hr, congruence_coordinate_eq annulus_bound_eq_ite hr, neg_mul]

open Classical in
def norm (x : configuration_space N) : ℝ := if h : x.EventualResidueModel then √(pairing_eq_weighted_sum h.choose x x) else 0
theorem place_norm_nonneg (x : configuration_space N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem FiniteLeftContinuousFiltration.norm_sq_eq_self_pairing (h : x.FiniteLeftContinuousFiltration I) : x.norm ^ 2 = pairing_eq_weighted_sum I x x := by
  have plus : x.EventualResidueModel := ⟨I, h⟩
  rw [norm, dite_eq_left plus, pairing_independent_of_finset (agree_on_finset_refl plus.choose_spec) (agree_on_finset_refl h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (residue_bound_nonneg _ _) fun _ _ => mul_self_nonneg _
theorem base_configuration_norm_zero : (exists_bounded_local_ideal_expansion : configuration_space N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((empty_configuration_filtration (I := ∅)).norm_sq_eq_self_pairing.trans (pairing_local_expansion_eq_zero _))
theorem EventualResidueModel.place_norm_eq_zero_iff (h : x.EventualResidueModel) : x.norm = 0 ↔ x = exists_bounded_local_ideal_expansion := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => eq_base_of_self_pairing_eq_zero h (by rw [← h.norm_sq_eq_self_pairing, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ base_configuration_norm_zero⟩
theorem EventualResidueModel.norm_scale_1 (h : x.EventualResidueModel) {ξ : ℝ} (hξ : 0 < ξ) : (x.eval_weighted_homogeneous_scale ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (place_norm_nonneg _) (mul_nonneg hξ.le (place_norm_nonneg _)) two_ne_zero, (h.eval_weighted_homogeneous_scale hξ).norm_sq_eq_self_pairing,
    scaled_pairing_identity x x hξ hξ, mul_pow, h.norm_sq_eq_self_pairing, sq]
theorem EventualResidueModel.norm_move (h : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.FiniteLeftContinuousFiltration (I ∪ J) := h.finite_left_continuous_filtration_mono Finset.subset_union_left
  have exists_polynomial_lift_with_support : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (place_norm_nonneg _) (place_norm_nonneg _) two_ne_zero, on.norm_sq_eq_self_pairing,
    (on.move exists_polynomial_lift_with_support.move_prefix_image.1 exists_polynomial_lift_with_support.move_prefix_image.2).norm_sq_eq_self_pairing, pairing_eq_weighted_sum, pairing_eq_weighted_sum, trace_congruence_move exists_polynomial_lift_with_support]
theorem norm_add_sq_of_disjoint (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_self_pairing, h.norm_sq_eq_self_pairing, h'.norm_sq_eq_self_pairing, self_pairing_add_blocks h h' hd]
theorem FiniteLeftContinuousFiltration.dist_scaled_eq_abs_sub_mul_norm (h : x.FiniteLeftContinuousFiltration I) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    configuration_dist I (x.eval_weighted_homogeneous_scale ξ) (x.eval_weighted_homogeneous_scale coordinate_values) = |ξ - coordinate_values| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ configuration_dist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (place_norm_nonneg _))
    two_ne_zero, dist_sq_eq_pairing_1 (h.eval_weighted_homogeneous_scale hξ) (h.eval_weighted_homogeneous_scale h_loc_11991), scaled_pairing_identity x x hξ hξ, scaled_pairing_identity x x h_loc_11991 h_loc_11991,
    scaled_pairing_identity x x hξ h_loc_11991, mul_pow, sq_abs, h.norm_sq_eq_self_pairing]
  ring
theorem FiniteLeftContinuousFiltration.configuration_dist_zero (h : x.FiniteLeftContinuousFiltration I) : configuration_dist I x exists_bounded_local_ideal_expansion = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ configuration_dist I _ _ from Real.sqrt_nonneg _) (place_norm_nonneg _) two_ne_zero,
    dist_sq_eq_pairing_1 h empty_configuration_filtration, pairing_local_expansion_eq_zero, pairing_local_expansion_eq_zero, h.norm_sq_eq_self_pairing]
  ring

theorem norm_sq_disjoint_sum {J : Type} (s : Finset J) (x : J → configuration_space N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (pol_100 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [filtration_sum_empty, base_configuration_norm_zero, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).FiniteLeftContinuousFiltration (A k) := fun k hk => h k (sub hk)
    have disjoint_span_image_1 : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [configuration_sum_insert, norm_add_sq_of_disjoint (h j (Finset.mem_insert_self j s)) (finite_filtration_sum_of_disjoint s x A on (hd.subset sub)) disjoint_span_image_1,
      ih on (hd.subset sub), Finset.sum_insert hj]
end configuration_space

open configuration_space in
theorem DisjointPrimeBlocks.norm_pow_eq_norm_combine {m : ℕ} (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}
    (h : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) :
    (c.pow x).norm = (configuration_space.combine_configurations (List.ofFn x)).norm := by
  have exists_uniform_weight_relation : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.linear_independence ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => exists_uniform_weight_relation k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).FiniteLeftContinuousFiltration (c.I' j k) := fun j k => (h j).move (c.mat_109 j k) (c.move_exceptional_integer j k)
  have block : ∀ j, (pol_100 Finset.univ fun k => (x j).move (c.g j k).1).FiniteLeftContinuousFiltration (Finset.univ.biUnion (c.I' j)) :=
    fun j => finite_filtration_sum_of_disjoint _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have weight_pos_1 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have paired_bounds_of_iterate_le : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => exists_uniform_weight_relation k k' fun e => ne (congrArg Sigma.fst e)
  simp only [DisjointPrimeBlocks.pow, of_fn_list_eq_univ_sum]
  rw [← pow_left_inj₀ (configuration_space.place_norm_nonneg _) (configuration_space.place_norm_nonneg _) two_ne_zero,
    norm_sq_disjoint_sum _ _ _ (fun j _ => (block j).eval_weighted_homogeneous_scale (weight_pos_1 j)) paired_bounds_of_iterate_le,
    norm_sq_disjoint_sum _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.disjoint_span_image_1 ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EventualResidueModel.norm_scale_1 ⟨_, block j⟩ (weight_pos_1 j), mul_pow, norm_sq_disjoint_sum _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => EventualResidueModel.norm_move ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open configuration_space in
theorem PositiveUnitWeights.norm_eventual_regular_eq (W : PositiveUnitWeights) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : (W.exists_ball_eventually_regular x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.nonempty_limit_model_reindex c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
    rw [hg x h, EventualResidueModel.norm_move ⟨I, h⟩ g.2]
  have exists_uniform_weight_relation : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (prime_measure_index.initial_term_injective e).1.symm
  rw [← pow_left_inj₀ (configuration_space.place_norm_nonneg _) (configuration_space.place_norm_nonneg _) two_ne_zero, PositiveUnitWeights.exists_ball_eventually_regular,
    norm_sq_disjoint_sum _ _ _ (fun c hc => (h.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc)) exists_uniform_weight_relation,
    Finset.sum_congr rfl fun c hc => by rw [EventualResidueModel.norm_scale_1 ⟨_, h.nonempty_limit_model_reindex c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end Ari_102
