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

private lemma hom_congruence_eq_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) : (F (exists_integral_tuple_of_valuation_bound I)).hom_congruence_of_trace_nondegenerate I r = 1 := by
  rw [trace_indicator_eq_ite le_rfl hr]; simp [hr.2]

private lemma exists_bounded_degree_rename {r : ℝ} (hr : r ∈ Set.Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) : (exists_bounded_local_ideal_expansion : configuration_space N).hom_congruence_of_trace_nondegenerate I r = 0 := by
  rw [exists_bounded_local_ideal_expansion, trace_indicator_eq_ite le_top hr, residue_bound_top_1]; simp [not_le.2 hr.1]

private lemma top_family_value_eq_neg_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) : (finite_family_element ⊤ I).hom_congruence_of_trace_nondegenerate I r = -1 := by
  have e := trace_congruence_translate (finite_filtration_of_relation (I := I) le_top) 1 hr
  rw [lift_top_one, exists_bounded_degree_rename hr] at e
  linarith

private lemma configuration_pairing_nonnegative (I : Finset N) (x : configuration_space N) : 0 ≤ pairing_eq_weighted_sum I x x :=
  intervalIntegral.integral_nonneg (residue_bound_nonneg _ _) fun _ _ => mul_self_nonneg _

theorem agree_on_finset.symm (h : agree_on_finset I x x') : agree_on_finset I x' x := agree_on_finset_symm h

theorem FiniteLeftContinuousFiltration.weighted_evaluation_set_inclusion (h : x.FiniteLeftContinuousFiltration I) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    agree_on_finset I (x.eval_weighted_homogeneous_scale ξ) (x.eval_weighted_homogeneous_scale coordinate_values) :=
  ⟨h.eval_weighted_homogeneous_scale hξ, h.eval_weighted_homogeneous_scale h_loc_11991, fun s t =>
    (le_total (s / ξ) (t / coordinate_values)).imp (fun e => galois_weight_bound_mono h e) fun e => galois_weight_bound_mono h e⟩

theorem FiniteLeftContinuousFiltration.filtration_agrees_on_finset (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x exists_bounded_local_ideal_expansion :=
  ⟨h, empty_configuration_filtration, fun s t => by rw [step_bound_formula]; exact conditional_bound_comparable (configuration_eval_condition x I s) _⟩

theorem agree_on_finset.lift' (h : agree_on_finset I x x') {ϱ h_loc_11591 : ℝ} (h_loc_1054 : 0 ≤ ϱ) (h_loc_5433 : 0 ≤ h_loc_11591) :
    agree_on_finset I (x.lift ϱ I) (x'.lift h_loc_11591 I) :=
  ⟨h.1.lift h_loc_1054, h.2.1.lift h_loc_5433, fun s t => by rw [annulus_bound_eq_shift, annulus_bound_eq_shift]; exact h.2.2 _ _⟩

theorem FiniteLeftContinuousFiltration.exists_agreeing_integral_tuple (h : x.FiniteLeftContinuousFiltration I) {ϱ h_loc_11591 : ℝ} (h_loc_1054 : 0 ≤ ϱ) (h_loc_5433 : 0 ≤ h_loc_11591) :
    agree_on_finset I (x.lift ϱ I) (x.lift h_loc_11591 I) ∧ agree_on_finset I (x.lift ϱ I) (F (exists_integral_tuple_of_valuation_bound I)) ∧
      agree_on_finset I x (finite_family_element ⊤ I) :=
  ⟨agree_on_finset_refl h |>.lift' h_loc_1054 h_loc_5433,
    ⟨h.lift h_loc_1054, filtration_of_evaluation_condition le_rfl, fun s t => by rw [annulus_bound_eq_ite]; exact conditional_bound_comparable (configuration_eval_condition _ I s) _⟩,
    ⟨h, finite_filtration_of_relation le_top, fun s t => by rw [annulus_filtration_eq_threshold]; exact conditional_bound_comparable (configuration_eval_condition x I s) _⟩⟩

theorem agree_on_finset.lift (h : agree_on_finset I x x') {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    agree_on_finset I (x.lift ϱ I) (x'.lift ϱ I) ∧ configuration_dist I (x.lift ϱ I) (x'.lift ϱ I) = configuration_dist I x x' := by
  refine ⟨h.lift' h_loc_1054 h_loc_1054, ?_⟩
  unfold configuration_dist
  rw [integral_bound_of_pointwise fun r hr => by rw [trace_congruence_translate h.1 ϱ hr, trace_congruence_translate h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem scaled_pairing_identity (x x' : configuration_space N) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    pairing_eq_weighted_sum I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) = ξ * coordinate_values * pairing_eq_weighted_sum I x x' := by
  simp only [pairing_eq_weighted_sum, trace_coordinate_scaling _ hξ, trace_coordinate_scaling _ h_loc_11991, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem agree_on_finset.eval_weighted_homogeneous_scale (h : agree_on_finset I x x') {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    agree_on_finset I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) ∧ pairing_eq_weighted_sum I (x.eval_weighted_homogeneous_scale ξ) (x'.eval_weighted_homogeneous_scale coordinate_values) = ξ * coordinate_values * pairing_eq_weighted_sum I x x' :=
  ⟨⟨h.1.eval_weighted_homogeneous_scale hξ, h.2.1.eval_weighted_homogeneous_scale h_loc_11991, fun s t => h.2.2 (s / ξ) (t / coordinate_values)⟩, scaled_pairing_identity x x' hξ h_loc_11991⟩

theorem exists_pairing_realization {Y Y' : RelationTerm N} (h : Y.power_series_evaluation_condition I) (le : Y ≤ Y') :
    agree_on_finset I (F Y) (F Y') ∧ pairing_eq_weighted_sum I (F Y) (F Y') = exists_uniform_residue_bound I Y' := by
  have h' : Y'.power_series_evaluation_condition I := le_trans h le
  refine ⟨⟨filtration_of_evaluation_condition h, filtration_of_evaluation_condition h', fun s t => ?_⟩, pairing_eq_residue_bound_of_le h le⟩
  rw [annulus_bound_eq_piecewise h, annulus_bound_eq_piecewise h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem pairing_independent_of_finset (h : agree_on_finset I x x') (h' : agree_on_finset I' x x') : pairing_eq_weighted_sum I x x' = pairing_eq_weighted_sum I' x x' := by
  have hx := h.1.intertwining_of_right_inverse h'.1
  have hx' := h.2.1.intertwining_of_right_inverse h'.2.1
  rw [pairing_eq_of_agree_on_finset hx hx' Finset.inter_subset_left h, pairing_eq_of_agree_on_finset hx hx' Finset.inter_subset_right h']

theorem weighted_pairing_comm_1 (I : Finset N) (x x' : configuration_space N) : pairing_eq_weighted_sum I x x' = pairing_eq_weighted_sum I x' x := by
  simp only [pairing_eq_weighted_sum]; congr 1; ext r; ring

private lemma integral_profile_mul (I : Finset N) (x x' : configuration_space N) :
    pairing_eq_weighted_sum I x x' = ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), integral_profile (frame_vanishing_and_independence I x) r * integral_profile (frame_vanishing_and_independence I x') r := by
  simp only [pairing_eq_weighted_sum, trace_integral_profile]

theorem dist_sq_eq_pairing_1 (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    configuration_dist I x x' ^ 2 = pairing_eq_weighted_sum I x x + pairing_eq_weighted_sum I x' x' - 2 * pairing_eq_weighted_sum I x x' := by
  rw [configuration_dist, Real.sq_sqrt (intervalIntegral.integral_nonneg (residue_bound_nonneg _ _) fun _ _ => sq_nonneg _)]
  simp only [integral_profile_mul, trace_integral_profile]
  have := (antitone_data_of_finite_filtration h).integral_sq_sub_eq (antitone_data_of_finite_filtration h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem pairing_cauchy_schwarz (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    pairing_eq_weighted_sum I x x' ^ 2 ≤ pairing_eq_weighted_sum I x x * pairing_eq_weighted_sum I x' x' := by
  simp only [integral_profile_mul]; exact (antitone_data_of_finite_filtration h).integral_profile_cauchy_schwarz (antitone_data_of_finite_filtration h')

set_option linter.unusedVariables false in
theorem translated_configuration_pairing (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    pairing_eq_weighted_sum I (x.lift ϱ I) x' = ϱ * pairing_eq_weighted_sum I (F (exists_integral_tuple_of_valuation_bound I)) x' + pairing_eq_weighted_sum I x x' := by
  have e : pairing_eq_weighted_sum I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I),
      (ϱ * ((F (exists_integral_tuple_of_valuation_bound I)).hom_congruence_of_trace_nondegenerate I r * x'.hom_congruence_of_trace_nondegenerate I r) + x.hom_congruence_of_trace_nondegenerate I r * x'.hom_congruence_of_trace_nondegenerate I r) := by
    unfold pairing_eq_weighted_sum
    exact integral_bound_of_pointwise fun r hr => by rw [trace_congruence_translate h ϱ hr, hom_congruence_eq_one hr]; ring
  have i₁ := (antitone_data_of_finite_filtration (filtration_of_evaluation_condition (I := I) le_rfl)).interval_integrable_mul_continuous (antitone_data_of_finite_filtration h')
  have i₂ := (antitone_data_of_finite_filtration h).interval_integrable_mul_continuous (antitone_data_of_finite_filtration h')
  simp only [← trace_integral_profile] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem pairing_eq_neg (h : x.FiniteLeftContinuousFiltration I) : pairing_eq_weighted_sum I (finite_family_element ⊤ I) x = -pairing_eq_weighted_sum I (F (exists_integral_tuple_of_valuation_bound I)) x := by
  unfold pairing_eq_weighted_sum
  rw [← intervalIntegral.integral_neg]
  exact integral_bound_of_pointwise fun r hr => by rw [top_family_value_eq_neg_one hr, hom_congruence_eq_one hr]; ring

open Classical in
def norm (x : configuration_space N) : ℝ := if h : x.EventualResidueModel then √(pairing_eq_weighted_sum h.choose x x) else 0

theorem place_norm_nonneg (x : configuration_space N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem FiniteLeftContinuousFiltration.norm_sq_eq_self_pairing (h : x.FiniteLeftContinuousFiltration I) : x.norm ^ 2 = pairing_eq_weighted_sum I x x := by
  have hp : x.EventualResidueModel := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (configuration_pairing_nonnegative _ _)]
  exact pairing_independent_of_finset (agree_on_finset_refl hp.choose_spec) (agree_on_finset_refl h)

private lemma norm_eq_of_sq_eq {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (place_norm_nonneg x), e, Real.sqrt_sq hb]

theorem base_configuration_norm_zero : (exists_bounded_local_ideal_expansion : configuration_space N).norm = 0 :=
  norm_eq_of_sq_eq le_rfl <| by rw [(empty_configuration_filtration (I := (∅ : Finset N))).norm_sq_eq_self_pairing, pairing_local_expansion_eq_zero]; ring

theorem EventualResidueModel.place_norm_eq_zero_iff (h : x.EventualResidueModel) : x.norm = 0 ↔ x = exists_bounded_local_ideal_expansion := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => eq_base_of_self_pairing_eq_zero hI ?_, fun e => e ▸ base_configuration_norm_zero⟩
  rw [← hI.norm_sq_eq_self_pairing, h0]; ring

theorem EventualResidueModel.norm_scale_1 (h : x.EventualResidueModel) {ξ : ℝ} (hξ : 0 < ξ) : (x.eval_weighted_homogeneous_scale ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine norm_eq_of_sq_eq (mul_nonneg hξ.le (place_norm_nonneg _)) ?_
  rw [(hI.eval_weighted_homogeneous_scale hξ).norm_sq_eq_self_pairing, scaled_pairing_identity _ _ hξ hξ, mul_pow, hI.norm_sq_eq_self_pairing]; ring

theorem EventualResidueModel.norm_move (h : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, blo_104⟩ := hg
  have hK := blo_104.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.finite_left_continuous_filtration_mono (Finset.subset_union_left (s₂ := J))
  refine norm_eq_of_sq_eq (place_norm_nonneg _) ?_
  rw [(hx.move hK.move_prefix_image.1 hK.move_prefix_image.2).norm_sq_eq_self_pairing, hx.norm_sq_eq_self_pairing]
  simp only [pairing_eq_weighted_sum, trace_congruence_move hK]

theorem norm_add_sq_of_disjoint (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_self_pairing, self_pairing_add_blocks h h' hd, h.norm_sq_eq_self_pairing, h'.norm_sq_eq_self_pairing]

theorem FiniteLeftContinuousFiltration.dist_scaled_eq_abs_sub_mul_norm (h : x.FiniteLeftContinuousFiltration I) {ξ coordinate_values : ℝ} (hξ : 0 < ξ) (h_loc_11991 : 0 < coordinate_values) :
    configuration_dist I (x.eval_weighted_homogeneous_scale ξ) (x.eval_weighted_homogeneous_scale coordinate_values) = |ξ - coordinate_values| * x.norm := by
  have e : configuration_dist I (x.eval_weighted_homogeneous_scale ξ) (x.eval_weighted_homogeneous_scale coordinate_values) = √((ξ - coordinate_values) ^ 2 * pairing_eq_weighted_sum I x x) := by
    simp only [configuration_dist, pairing_eq_weighted_sum, trace_coordinate_scaling _ hξ, trace_coordinate_scaling _ h_loc_11991, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.norm_sq_eq_self_pairing, Real.sqrt_sq (place_norm_nonneg _)]

theorem FiniteLeftContinuousFiltration.configuration_dist_zero (h : x.FiniteLeftContinuousFiltration I) : configuration_dist I x exists_bounded_local_ideal_expansion = x.norm := by
  rw [← Real.sqrt_sq (place_norm_nonneg x), h.norm_sq_eq_self_pairing, configuration_dist, pairing_eq_weighted_sum]
  congr 1
  exact integral_bound_of_pointwise fun r hr => by rw [exists_bounded_degree_rename hr]; ring

theorem norm_sq_disjoint_sum {J : Type} (s : Finset J) (x : J → configuration_space N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (pol_100 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [filtration_sum_empty, base_configuration_norm_zero]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).FiniteLeftContinuousFiltration (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [configuration_sum_insert, norm_add_sq_of_disjoint (h j (Finset.mem_insert_self _ _)) (finite_filtration_sum_of_disjoint s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end configuration_space

open configuration_space in
theorem DisjointPrimeBlocks.norm_pow_eq_norm_combine {m : ℕ} (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}
    (h : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) :
    (c.pow x).norm = (configuration_space.combine_configurations (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).FiniteLeftContinuousFiltration (c.I' j k) := fun j k => (h j).move (c.mat_109 j k) (c.move_exceptional_integer j k)
  have hB : ∀ j, (pol_100 Finset.univ fun k => (x j).move (c.g j k).1).FiniteLeftContinuousFiltration (Finset.univ.biUnion (c.I' j)) := fun j =>
    finite_filtration_sum_of_disjoint _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.linear_independence fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine norm_eq_of_sq_eq (place_norm_nonneg _) ?_
  simp only [DisjointPrimeBlocks.pow, of_fn_list_eq_univ_sum]
  rw [norm_sq_disjoint_sum _ _ _ (fun j _ => (hB j).eval_weighted_homogeneous_scale (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.linear_independence fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sq_disjoint_sum _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.disjoint_span_image_1 hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have tan_101 : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [EventualResidueModel.norm_scale_1 ⟨_, hB j⟩ (hq j), mul_pow, norm_sq_disjoint_sum _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.linear_independence fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [EventualResidueModel.norm_move ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open configuration_space in
theorem PositiveUnitWeights.norm_eventual_regular_eq (W : PositiveUnitWeights) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : (W.exists_ball_eventually_regular x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.nonempty_limit_model_reindex c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
    rw [hg x hI]; exact EventualResidueModel.norm_move ⟨I, hI⟩ g.2
  refine norm_eq_of_sq_eq (place_norm_nonneg _) ?_
  rw [PositiveUnitWeights.exists_ball_eventually_regular, norm_sq_disjoint_sum _ _ (fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) (fun c hc => (hI.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (prime_measure_index.initial_term_injective e).1.symm]
  calc ∑ c ∈ W.s, ((x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [EventualResidueModel.norm_scale_1 ⟨_, hI.nonempty_limit_model_reindex c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end Ari_102
