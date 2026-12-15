module

public import P.Core_M84332
public import P.ExistsResidueSpecialization_M85227
import P.AffineRatioCoverCompatibility_M06497
import P.LogQuadraticBound_M46987

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

theorem quotient_entropy_eq (I : Finset N) (Y : RelationTerm N) :
    exists_uniform_residue_bound I Y = complex_function_condition_2.H fun a : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) => Quotient.mk Y (exists_countable_compatible_extension I a) :=
  FiniteConfigurations_3.quotient_entropy_eq I Y
theorem residue_bound_nonneg (I : Finset N) (Y : RelationTerm N) : 0 ≤ exists_uniform_residue_bound I Y :=
  (quotient_entropy_eq I Y).symm ▸ complex_function_condition_2.entropy_nonneg _
theorem residue_bound_top_1 (I : Finset N) : exists_uniform_residue_bound I (⊤ : RelationTerm N) = 0 :=
  FiniteConfigurations_3.residue_bound_top_1 I
theorem residue_bound_antitone (I : Finset N) {Y Y' : RelationTerm N} (h : Y ≤ Y') : exists_uniform_residue_bound I Y' ≤ exists_uniform_residue_bound I Y :=
  FiniteConfigurations_3.residue_bound_antitone I h
theorem eq_of_residue_bound_le {I : Finset N} {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I) (h : Y ≤ Y') (e : exists_uniform_residue_bound I Y ≤ exists_uniform_residue_bound I Y') :
    Y = Y' :=
  FiniteConfigurations_3.eq_of_residue_bound_le hY h e
theorem residue_bound_eq_of_evaluation {I I' : Finset N} (h : I ⊆ I') {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I' Y = exists_uniform_residue_bound I Y :=
  FiniteConfigurations_3.residue_bound_eq_of_evaluation h hY
theorem residue_bound_union_inf {I I' : Finset N} (h : Disjoint I I') {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I)
    (hY' : Y'.power_series_evaluation_condition I') : exists_uniform_residue_bound (I ∪ I') (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I' Y' :=
  FiniteConfigurations_3.residue_bound_union_inf h hY hY'

namespace configuration_space
variable {I I' : Finset N} {x x' y : configuration_space N}
theorem FiniteLeftContinuousFiltration.finite_left_continuous_filtration_mono (h : x.FiniteLeftContinuousFiltration I) (le : I ⊆ I') : x.FiniteLeftContinuousFiltration I' :=
  coefficient_order_condition.finite_left_continuous_filtration_mono_1 h le
theorem FiniteLeftContinuousFiltration.intertwining_of_right_inverse (h : x.FiniteLeftContinuousFiltration I) (h' : x.FiniteLeftContinuousFiltration I') : x.FiniteLeftContinuousFiltration (I ∩ I') :=
  FiniteConfigurations_3.finite_filtration_inter h h'
theorem exists_common_number_field_extension {κ : Type} [Finite κ] (x : κ → configuration_space N) (h : ∀ i, (x i).EventualResidueModel) : ∃ I, ∀ i, (x i).FiniteLeftContinuousFiltration I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).finite_left_continuous_filtration_mono (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem filtration_of_evaluation_condition {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (F Y).FiniteLeftContinuousFiltration I :=
  FiniteConfigurations_3.eq_piecewise_filtration Y I ▸ (FiniteConfigurations_3.relation_path_two_steps h 0 1 zero_le_one).finite_filtration_move
theorem finite_filtration_of_relation {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (finite_family_element Y I).FiniteLeftContinuousFiltration I :=
  FiniteConfigurations_3.configuration_filtration_eq Y I ▸ (FiniteConfigurations_3.relation_path_two_steps h (-1) 0 neg_one_lt_zero.le).finite_filtration_move
theorem empty_configuration_filtration : (exists_bounded_local_ideal_expansion : configuration_space N).FiniteLeftContinuousFiltration I :=
  filtration_of_evaluation_condition le_top
theorem chain_of_power_series_evaluation {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (F Y).ProjectiveKobayashiChain :=
  ⟨⟨I, filtration_of_evaluation_condition h⟩, fun _ ht => ite_eq_left ht⟩
theorem FiniteLeftContinuousFiltration.eval_weighted_homogeneous_scale (h : x.FiniteLeftContinuousFiltration I) {ξ : ℝ} (hξ : 0 < ξ) : (x.eval_weighted_homogeneous_scale ξ).FiniteLeftContinuousFiltration I := by
  rw [← FiniteConfigurations_3.configuration_of_annulus_bound h, FiniteConfigurations_3.scale_configuration hξ]
  exact ((FiniteConfigurations_3.increasing_path_of_intervals h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).finite_filtration_move
theorem FiniteLeftContinuousFiltration.add (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : (x.add x').FiniteLeftContinuousFiltration (I ∪ I') :=
  FiniteConfigurations_3.relative_annulus_bound_inf h h' hd ▸ ((FiniteConfigurations_3.increasing_path_of_intervals h).log_quadratic_bound (FiniteConfigurations_3.increasing_path_of_intervals h')).finite_filtration_move
theorem FiniteLeftContinuousFiltration.move (h : x.FiniteLeftContinuousFiltration I) {g : Equiv.Perm (local_residue_space N)} (h₁ : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I')
    (h₂ : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I') : (x.move g).FiniteLeftContinuousFiltration I' := by
  rw [← FiniteConfigurations_3.configuration_of_annulus_bound h, FiniteConfigurations_3.configuration_move h₂]
  exact ((FiniteConfigurations_3.increasing_path_of_intervals h).move h₁).finite_filtration_move
theorem EventualResidueModel.move (h : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) : (x.move g).EventualResidueModel :=
  coefficient_order_condition.eventual_residue_model_move_1 h hg (hg.imp fun _ => Renaming.exi_104)
theorem FiniteLeftContinuousFiltration.move_eq_self_of_support (h : x.FiniteLeftContinuousFiltration I') {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← FiniteConfigurations_3.configuration_of_annulus_bound h, FiniteConfigurations_3.configuration_move (FiniteConfigurations_3.move_exceptional_integer_of_disjoint hg hd)]
  congr 1
  exact funext fun t => hg.move_eq_self_of_support hd (FiniteConfigurations_3.configuration_eval_condition x I' t)
theorem FiniteLeftContinuousFiltration.lift (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) : (x.lift ϱ I).FiniteLeftContinuousFiltration I :=
  ((FiniteConfigurations_3.increasing_path_of_intervals h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).finite_filtration_move
theorem FiniteLeftContinuousFiltration.eventually_lift_projective_chain (h : x.FiniteLeftContinuousFiltration I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).ProjectiveKobayashiChain := by
  obtain ⟨t₀, ht₀⟩ := (FiniteConfigurations_3.increasing_path_of_intervals h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (FiniteConfigurations_3.inf_exceptional_eq_bot ?_)⟩
  exact ((FiniteConfigurations_3.increasing_path_of_intervals h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : configuration_space N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem add_zero_and_zero_add (x : configuration_space N) : x.add exists_bounded_local_ideal_expansion = x := by
  funext t
  simp only [add, coefficient_order_condition.configuration_step_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem weighted_scale_one (x : configuration_space N) : x.eval_weighted_homogeneous_scale 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem weighted_scale_mul_1 (ξ coordinate_values : ℝ) (x : configuration_space N) : (x.eval_weighted_homogeneous_scale coordinate_values).eval_weighted_homogeneous_scale ξ = x.eval_weighted_homogeneous_scale (ξ * coordinate_values) :=
  funext fun t => congrArg x (div_div t ξ coordinate_values)
theorem eval_weighted_scale_eq_self {ξ : ℝ} (hξ : 0 < ξ) : (exists_bounded_local_ideal_expansion : configuration_space N).eval_weighted_homogeneous_scale ξ = exists_bounded_local_ideal_expansion := by
  funext t
  simp only [eval_weighted_homogeneous_scale, coefficient_order_condition.configuration_step_apply, FiniteConfigurations_3.div_nonpos_iff_of_pos hξ]
theorem map_add_eq_mul_1 {ξ : ℝ} (hξ : 0 < ξ) (x x' : configuration_space N) : (x.add x').eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).add (x'.eval_weighted_homogeneous_scale ξ) := by
  funext t
  simp only [eval_weighted_homogeneous_scale, add, FiniteConfigurations_3.div_nonpos_iff_of_pos hξ]
theorem exists_uniform_ultrafilter_bound (g : Equiv.Perm (local_residue_space N)) (ξ : ℝ) (x : configuration_space N) :
    (x.eval_weighted_homogeneous_scale ξ).move g = (x.move g).eval_weighted_homogeneous_scale ξ := rfl
theorem move_add (g : Equiv.Perm (local_residue_space N)) (x x' : configuration_space N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [RelationTerm.move_sup g _ _, RelationTerm.move_inf g _ _]
theorem move_base_configuration (g : Equiv.Perm (local_residue_space N)) : (exists_bounded_local_ideal_expansion : configuration_space N).move g = exists_bounded_local_ideal_expansion := by
  funext t
  simp only [move, coefficient_order_condition.configuration_step_apply]
  split_ifs
  exacts [FiniteConfigurations_3.move_bot_1 g, FiniteConfigurations_3.move_top_1 g]
theorem move_map (g : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [FiniteConfigurations_3.move_bot_1 g, rfl, FiniteConfigurations_3.move_top_1 g]
theorem FiniteLeftContinuousFiltration.local_test_iff_exists_nearby_root (h : x.FiniteLeftContinuousFiltration I) : x.lift 0 I = x := by
  simp only [FiniteConfigurations_3.pow_mul_mod_by_monic, sub_zero]
  exact FiniteConfigurations_3.configuration_of_annulus_bound h
theorem FiniteLeftContinuousFiltration.lift_lift_1 (h : x.FiniteLeftContinuousFiltration I) (ϱ h_loc_11591 : ℝ) : (x.lift ϱ I).lift h_loc_11591 I = x.lift (ϱ + h_loc_11591) I := by
  rw [FiniteConfigurations_3.pow_mul_mod_by_monic h_loc_11591, FiniteConfigurations_3.pow_mul_mod_by_monic ϱ, FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.configuration_of_terms_recovers_bound fun _ => FiniteConfigurations_3.configuration_eval_condition x I _]
  simp only [sub_sub, add_comm h_loc_11591 ϱ]
theorem lift_top_one : (finite_family_element ⊤ I).lift 1 I = (exists_bounded_local_ideal_expansion : configuration_space N) := by
  rw [exists_bounded_local_ideal_expansion, FiniteConfigurations_3.eq_piecewise_filtration ⊤ I, FiniteConfigurations_3.configuration_filtration_eq, FiniteConfigurations_3.pow_mul_mod_by_monic,
    FiniteConfigurations_3.configuration_of_terms_recovers_bound (FiniteConfigurations_3.relation_path_two_steps le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem lift_add_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [FiniteConfigurations_3.relative_annulus_bound_inf h h' hd, FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.pow_mul_mod_by_monic,
    FiniteConfigurations_3.configuration_of_terms_recovers_bound ((FiniteConfigurations_3.increasing_path_of_intervals h).log_quadratic_bound (FiniteConfigurations_3.increasing_path_of_intervals h')).on,
    FiniteConfigurations_3.configuration_inf_eq_union (fun _ => FiniteConfigurations_3.configuration_eval_condition x I _) (fun _ => FiniteConfigurations_3.configuration_eval_condition x' I' _) hd]
theorem eval_scale_lift {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : configuration_space N) :
    (x.lift ϱ I).eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).lift (ξ * ϱ) I := by
  rw [FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.scale_configuration hξ]
  simp only [relative_differential_annulus_bound, eval_weighted_homogeneous_scale, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem lift_move_eq_move_lift {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (ϱ : ℝ) (x : configuration_space N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.pow_mul_mod_by_monic, FiniteConfigurations_3.configuration_move hg.move_prefix_image.2]
  simp only [relative_differential_annulus_bound, move, RelationTerm.move_sup, hg.move_prefix_image.1]

def pol_100 {J : Type} (s : Finset J) (x : J → configuration_space N) : configuration_space N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem filtration_sum_empty {J : Type} (x : J → configuration_space N) : pol_100 ∅ x = exists_bounded_local_ideal_expansion :=
  funext fun t => by rw [pol_100, coefficient_order_condition.configuration_step_apply, Finset.sup_empty, Finset.inf_empty]
theorem configuration_sum_insert {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → configuration_space N) :
    pol_100 (insert j s) x = (x j).add (pol_100 s x) := by
  funext t
  simp only [pol_100, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_bi_union_of_pairwise {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem finite_filtration_sum_of_disjoint {J : Type} (s : Finset J) (x : J → configuration_space N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (pol_100 s x).FiniteLeftContinuousFiltration (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact filtration_sum_empty x ▸ empty_configuration_filtration
  | insert j s hj ih =>
    rw [configuration_sum_insert, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_bi_union_of_pairwise hj hd)
private theorem filtration_sum_congr {J : Type} {s : Finset J} {x y : J → configuration_space N} (h : ∀ j ∈ s, x j = y j) :
    pol_100 s x = pol_100 s y := by
  funext t
  rw [pol_100, pol_100, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem weighted_sum_dvd_triples_le {J : Type} (s : Finset J) : pol_100 s (fun _ => (exists_bounded_local_ideal_expansion : configuration_space N)) = exists_bounded_local_ideal_expansion := by
  funext t
  simp only [pol_100, coefficient_order_condition.configuration_step_apply]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem weighted_log_sum_bound {J : Type} (s : Finset J) (x : J → configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) :
    pol_100 s (fun j => (x j).eval_weighted_homogeneous_scale ξ) = (pol_100 s x).eval_weighted_homogeneous_scale ξ := by
  funext t
  simp only [pol_100, eval_weighted_homogeneous_scale, FiniteConfigurations_3.div_nonpos_iff_of_pos hξ]
private theorem character_sum_measurable_bound {J : Type} (s : Finset J) (x y : J → configuration_space N) :
    pol_100 s (fun j => (x j).add (y j)) = (pol_100 s x).add (pol_100 s y) := by
  funext t
  simp only [pol_100, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem weighted_scale_eval_commute (ξ coordinate_values : ℝ) (x : configuration_space N) : (x.eval_weighted_homogeneous_scale coordinate_values).eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).eval_weighted_homogeneous_scale coordinate_values := by
  rw [weighted_scale_mul_1, weighted_scale_mul_1, mul_comm]
private theorem exists_renaming_bi_union {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (local_residue_space N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → configuration_space N, (∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j)) →
      pol_100 s (fun j => (x j).move (g j)) = (pol_100 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.tendsto_of_flat_valuation_transfer _, fun x _ => by rw [filtration_sum_empty, filtration_sum_empty, move_one]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_bi_union_of_pairwise hj hd
    have h_ne_zero_181 := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (h_ne_zero_181.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).FiniteLeftContinuousFiltration (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h_mem_588 := (finite_filtration_sum_of_disjoint s x A hs hds).move hg'.move_prefix_image.1 hg'.move_prefix_image.2
    rw [configuration_sum_insert, configuration_sum_insert, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_eq_self_of_support hg' hdj.symm, h_mem_588.move_eq_self_of_support h_ne_zero_181 hdj]

end configuration_space

structure ConfigurationCone (Q : configuration_space N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.EventualResidueModel
  zero : Q configuration_space.exists_bounded_local_ideal_expansion
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.eval_weighted_homogeneous_scale ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → admissible_permutation g → Q (x.move g)
theorem configuration_chain_closed : ConfigurationCone (configuration_space.ProjectiveKobayashiChain : configuration_space N → Prop) := by
  refine ⟨And.left, configuration_space.chain_of_power_series_evaluation (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.eval_weighted_homogeneous_scale hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((FiniteConfigurations_3.div_nonpos_iff_of_pos hξ).2 ht)
  · rw [configuration_space.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [configuration_space.move, h.2 t ht, FiniteConfigurations_3.move_bot_1]
theorem eventual_residue_model_closure : ConfigurationCone (configuration_space.EventualResidueModel : configuration_space N → Prop) :=
  ⟨id, ⟨∅, configuration_space.empty_configuration_filtration⟩, fun h hξ => h.imp fun _ h => h.eval_weighted_homogeneous_scale hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace configuration_space
variable {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
def combine_configurations (l : List (configuration_space prime_measure_index)) : configuration_space prime_measure_index := l.foldr configuration_space.add configuration_space.exists_bounded_local_ideal_expansion
theorem of_fn_list_eq_univ_sum {n : ℕ} (x : Fin n → configuration_space prime_measure_index) : combine_configurations (List.ofFn x) = pol_100 Finset.univ x := by
  induction n with
  | zero => exact (filtration_sum_empty x).symm
  | succ n ih =>
    rw [List.ofFn_succ, combine_configurations, List.foldr_cons, ← combine_configurations, ih, Fin.univ_succ]
    funext t
    simp only [pol_100, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem FiniteLeftContinuousFiltration.nonempty_limit_model_reindex (h : x.FiniteLeftContinuousFiltration I) (c : ℕ) : (x.nonempty_limit_model_reindex c).FiniteLeftContinuousFiltration (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := exists_configuration_permutation c I
  exact hg x h ▸ h.move h₁ h₂
theorem limit_model_reindex_eq (c : ℕ) : (exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).nonempty_limit_model_reindex c = exists_bounded_local_ideal_expansion := by
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c ∅
  rw [hg _ empty_configuration_filtration, move_base_configuration]
theorem reindex_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : configuration_space prime_measure_index) : (x.eval_weighted_homogeneous_scale ξ).nonempty_limit_model_reindex c = (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale ξ := by
  funext t
  simp only [nonempty_limit_model_reindex, eval_weighted_homogeneous_scale, FiniteConfigurations_3.div_nonpos_iff_of_pos hξ]
theorem reindex_add_of_disjoint (c : ℕ) {I' : Finset prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    (x.add x').nonempty_limit_model_reindex c = (x.nonempty_limit_model_reindex c).add (x'.nonempty_limit_model_reindex c) := by
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.finite_left_continuous_filtration_mono Finset.subset_union_left),
    hg _ (h'.finite_left_continuous_filtration_mono Finset.subset_union_right), move_add]
end configuration_space

structure DisjointPrimeBlocks (m : ℕ) where
  I : Fin m → Finset prime_measure_index
  disjoint_span_image_1 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → configuration_permutation_subgroup prime_measure_index
  I' : ∀ j, Fin (q j) → Finset prime_measure_index
  mat_109 : ∀ j k, RelationTerm.move (g j k).1 (exists_integral_tuple_of_valuation_bound (I j)) = exists_integral_tuple_of_valuation_bound (I' j k)
  move_exceptional_integer : ∀ j k, RelationTerm.move (g j k).1 (exists_common_exceptional_integer (I j)) = exists_common_exceptional_integer (I' j k)
  linear_independence : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def DisjointPrimeBlocks.pow {m : ℕ} (c : DisjointPrimeBlocks m) (x : Fin m → configuration_space prime_measure_index) : configuration_space prime_measure_index :=
  configuration_space.combine_configurations (List.ofFn fun j =>
    (configuration_space.combine_configurations (List.ofFn fun k => (x j).move (c.g j k).1)).eval_weighted_homogeneous_scale (1 / √(c.q j)))

namespace DisjointPrimeBlocks
variable {m : ℕ} (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}
private theorem weighted_norm_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem eventual_residue_models_of_filtrations (h : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) : (c.pow x).EventualResidueModel ∧ (configuration_space.combine_configurations (List.ofFn x)).EventualResidueModel := by
  simp only [pow, configuration_space.of_fn_list_eq_univ_sum]
  refine ⟨⟨_, configuration_space.finite_filtration_sum_of_disjoint _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, configuration_space.finite_filtration_sum_of_disjoint _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.disjoint_span_image_1 ne⟩⟩
  · refine (configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun k _ => (h j).move (c.mat_109 j k) (c.move_exceptional_integer j k)) fun k _ k' _ ne => ?_).eval_weighted_homogeneous_scale
      (c.weighted_norm_pos j)
    exact c.linear_independence (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.linear_independence (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem pow_eq_combined_weight {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → configuration_space prime_measure_index) :
    c.pow (fun j => (x j).eval_weighted_homogeneous_scale ξ) = (c.pow x).eval_weighted_homogeneous_scale ξ ∧
      configuration_space.combine_configurations (List.ofFn fun j => (x j).eval_weighted_homogeneous_scale ξ) = (configuration_space.combine_configurations (List.ofFn x)).eval_weighted_homogeneous_scale ξ := by
  simp only [pow, configuration_space.of_fn_list_eq_univ_sum, configuration_space.exists_uniform_ultrafilter_bound, configuration_space.weighted_log_sum_bound _ _ hξ, configuration_space.weighted_scale_eval_commute _ ξ, and_self]
theorem configuration_map_basepoint : c.pow (fun _ => configuration_space.exists_bounded_local_ideal_expansion) = configuration_space.exists_bounded_local_ideal_expansion ∧
    configuration_space.combine_configurations (List.ofFn fun _ : Fin m => configuration_space.exists_bounded_local_ideal_expansion) = configuration_space.exists_bounded_local_ideal_expansion := by
  simp only [pow, configuration_space.of_fn_list_eq_univ_sum, configuration_space.move_base_configuration, configuration_space.weighted_sum_dvd_triples_le, configuration_space.eval_weighted_scale_eq_self (c.weighted_norm_pos _),
    and_self]
end DisjointPrimeBlocks

structure PositiveUnitWeights where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace PositiveUnitWeights
variable (W : PositiveUnitWeights) {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
def exists_ball_eventually_regular (x : configuration_space prime_measure_index) : configuration_space prime_measure_index := configuration_space.pol_100 W.s fun c => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c)
def extract_weighted_indices (I : Finset prime_measure_index) : Finset prime_measure_index := W.s.biUnion fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)
private theorem pairwise_disjoint_index_images (I : Finset prime_measure_index) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (prime_measure_index.initial_term_injective e).1.symm
theorem finite_filtration_bi_union (h : x.FiniteLeftContinuousFiltration I) : (W.exists_ball_eventually_regular x).FiniteLeftContinuousFiltration (W.extract_weighted_indices I) :=
  configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun c hc => (h.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc)) (W.pairwise_disjoint_index_images I)
theorem disjoint_singleton_of_level_ne (h : Disjoint I I') : Disjoint (W.extract_weighted_indices I) (W.extract_weighted_indices I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [extract_weighted_indices, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((prime_measure_index.initial_term_injective e).2 ▸ hb)
theorem homogeneous_linear_eval_zero : W.exists_ball_eventually_regular configuration_space.exists_bounded_local_ideal_expansion = configuration_space.exists_bounded_local_ideal_expansion :=
  (configuration_space.filtration_sum_congr fun c hc => by rw [configuration_space.limit_model_reindex_eq, configuration_space.eval_weighted_scale_eq_self (W.pos c hc)]).trans
    (configuration_space.weighted_sum_dvd_triples_le W.s)
theorem regular_map_weighted_scale {ξ : ℝ} (hξ : 0 < ξ) (x : configuration_space prime_measure_index) : W.exists_ball_eventually_regular (x.eval_weighted_homogeneous_scale ξ) = (W.exists_ball_eventually_regular x).eval_weighted_homogeneous_scale ξ :=
  (configuration_space.filtration_sum_congr fun c _ => by rw [configuration_space.reindex_scale c hξ, configuration_space.weighted_scale_eval_commute]).trans (configuration_space.weighted_log_sum_bound W.s _ hξ)
theorem regular_map_add (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    W.exists_ball_eventually_regular (x.add x') = (W.exists_ball_eventually_regular x).add (W.exists_ball_eventually_regular x') :=
  (configuration_space.filtration_sum_congr fun c hc => by rw [configuration_space.reindex_add_of_disjoint c h h' hd, configuration_space.map_add_eq_mul_1 (W.pos c hc)]).trans
    (configuration_space.character_sum_measurable_bound W.s _ _)
theorem extend_algebraically_independent_coordinates {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I) :
    ∃ g', admissible_permutation g' ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → W.exists_ball_eventually_regular (x.move g) = (W.exists_ball_eventually_regular x).move g' := by
  choose r h₁ h₂ hr using fun c => exists_configuration_permutation c I
  obtain ⟨g', hg', hsum⟩ := configuration_space.exists_renaming_bi_union W.s _ (W.pairwise_disjoint_index_images I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => FiniteConfigurations_3.renaming_conj hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, ← hsum _ fun c hc => (hx.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc)]
  refine configuration_space.filtration_sum_congr fun c _ => ?_
  rw [configuration_space.exists_uniform_ultrafilter_bound, hr c _ (hx.move hg.move_prefix_image.1 hg.move_prefix_image.2), hr c x hx, ← configuration_space.move_mul,
    ← configuration_space.move_mul, inv_mul_cancel_right]
end PositiveUnitWeights

end Ari_102
