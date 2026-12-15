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
theorem residue_bound_top_1 (I : Finset N) : exists_uniform_residue_bound I (⊤ : RelationTerm N) = 0 := FiniteConfigurations_3.residue_bound_top_1 I
theorem residue_bound_antitone (I : Finset N) {Y Y' : RelationTerm N} (h : Y ≤ Y') : exists_uniform_residue_bound I Y' ≤ exists_uniform_residue_bound I Y := FiniteConfigurations_3.residue_bound_antitone I h
theorem residue_bound_nonneg (I : Finset N) (Y : RelationTerm N) : 0 ≤ exists_uniform_residue_bound I Y := (residue_bound_top_1 I).symm.le.trans (residue_bound_antitone I le_top)
theorem eq_of_residue_bound_le {I : Finset N} {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I) (h : Y ≤ Y') (e : exists_uniform_residue_bound I Y ≤ exists_uniform_residue_bound I Y') :
    Y = Y' := FiniteConfigurations_3.eq_of_residue_bound_le hY h e
theorem residue_bound_eq_of_evaluation {I I' : Finset N} (h : I ⊆ I') {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I' Y = exists_uniform_residue_bound I Y :=
  FiniteConfigurations_3.residue_bound_eq_of_evaluation h hY
theorem residue_bound_union_inf {I I' : Finset N} (h : Disjoint I I') {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I)
    (hY' : Y'.power_series_evaluation_condition I') : exists_uniform_residue_bound (I ∪ I') (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I' Y' := FiniteConfigurations_3.residue_bound_union_inf h hY hY'

namespace configuration_space
open FiniteConfigurations_3
variable {I I' : Finset N} {x x' y : configuration_space N}
theorem FiniteLeftContinuousFiltration.finite_left_continuous_filtration_mono (h : x.FiniteLeftContinuousFiltration I) (le : I ⊆ I') : x.FiniteLeftContinuousFiltration I' := coefficient_order_condition.finite_left_continuous_filtration_mono_1 h le
theorem FiniteLeftContinuousFiltration.intertwining_of_right_inverse (h : x.FiniteLeftContinuousFiltration I) (h' : x.FiniteLeftContinuousFiltration I') : x.FiniteLeftContinuousFiltration (I ∩ I') := finite_filtration_inter h h'
theorem exists_common_number_field_extension {κ : Type} [Finite κ] (x : κ → configuration_space N) (h : ∀ i, (x i).EventualResidueModel) : ∃ I, ∀ i, (x i).FiniteLeftContinuousFiltration I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).finite_left_continuous_filtration_mono (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem filtration_of_evaluation_condition {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (F Y).FiniteLeftContinuousFiltration I := by
  rw [eq_piecewise_filtration Y I]; exact (relation_path_two_steps h 0 1 zero_le_one).finite_filtration_move
theorem finite_filtration_of_relation {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (finite_family_element Y I).FiniteLeftContinuousFiltration I := by
  rw [configuration_filtration_eq Y I]; exact (relation_path_two_steps h (-1) 0 (by norm_num)).finite_filtration_move
theorem empty_configuration_filtration : (exists_bounded_local_ideal_expansion : configuration_space N).FiniteLeftContinuousFiltration I := coefficient_order_condition.empty_configuration_filtration.finite_left_continuous_filtration_mono (Finset.empty_subset I)
theorem chain_of_power_series_evaluation {Y : RelationTerm N} (h : Y.power_series_evaluation_condition I) : (F Y).ProjectiveKobayashiChain :=
  ⟨⟨I, filtration_of_evaluation_condition h⟩, fun t ht => by simp [F, ht]⟩
theorem FiniteLeftContinuousFiltration.eval_weighted_homogeneous_scale (h : x.FiniteLeftContinuousFiltration I) {ξ : ℝ} (hξ : 0 < ξ) : (x.eval_weighted_homogeneous_scale ξ).FiniteLeftContinuousFiltration I := by
  rw [← configuration_of_annulus_bound h, scale_configuration hξ]
  exact ((increasing_path_of_intervals h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).finite_filtration_move
theorem FiniteLeftContinuousFiltration.add (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : (x.add x').FiniteLeftContinuousFiltration (I ∪ I') := by
  rw [relative_annulus_bound_inf h h' hd]; exact ((increasing_path_of_intervals h).log_quadratic_bound (increasing_path_of_intervals h')).finite_filtration_move
theorem FiniteLeftContinuousFiltration.move (h : x.FiniteLeftContinuousFiltration I) {g : Equiv.Perm (local_residue_space N)} (h₁ : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I')
    (h₂ : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I') : (x.move g).FiniteLeftContinuousFiltration I' := by
  rw [← configuration_of_annulus_bound h, configuration_move h₂]; exact ((increasing_path_of_intervals h).move h₁).finite_filtration_move
theorem EventualResidueModel.move (h : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) : (x.move g).EventualResidueModel := by
  obtain ⟨J, blo_104⟩ := hg
  exact coefficient_order_condition.eventual_residue_model_move_1 h ⟨J, blo_104⟩ ⟨J, blo_104.exi_104⟩
theorem FiniteLeftContinuousFiltration.move_eq_self_of_support (h : x.FiniteLeftContinuousFiltration I') {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show RelationTerm.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.move_eq_self_of_support hg hd (h.pos t ht)
  · rw [h.neg t ht, RelationTerm.move_inf, Renaming.move_eq_self_of_support hg hd (configuration_eval_condition x I' t), move_exceptional_integer_of_disjoint hg hd]
theorem FiniteLeftContinuousFiltration.lift (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) : (x.lift ϱ I).FiniteLeftContinuousFiltration I := by
  rw [pow_mul_mod_by_monic]
  exact ((increasing_path_of_intervals h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).finite_filtration_move
theorem FiniteLeftContinuousFiltration.eventually_lift_projective_chain (h : x.FiniteLeftContinuousFiltration I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).ProjectiveKobayashiChain := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ h_loc_1054
  refine ⟨⟨I, h.lift (le_of_max_le_left h_loc_1054)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right h_loc_1054]))
  simp only [configuration_space.lift, ht, ↓reduceIte, configuration_space.relative_differential_annulus_bound, hs, bot_sup_eq, exceptional_inf_eq_bot]
theorem add_comm' (x x' : configuration_space N) : x.add x' = x'.add x := by
  funext t; simp only [configuration_space.add]; rw [sup_comm, inf_comm]
theorem add_zero_and_zero_add (x : configuration_space N) : x.add exists_bounded_local_ideal_expansion = x := by
  funext t; simp only [configuration_space.add, coefficient_order_condition.configuration_step_apply]; split_ifs <;> simp
theorem weighted_scale_one (x : configuration_space N) : x.eval_weighted_homogeneous_scale 1 = x := by funext t; simp [configuration_space.eval_weighted_homogeneous_scale]
theorem weighted_scale_mul_1 (ξ coordinate_values : ℝ) (x : configuration_space N) : (x.eval_weighted_homogeneous_scale coordinate_values).eval_weighted_homogeneous_scale ξ = x.eval_weighted_homogeneous_scale (ξ * coordinate_values) := by
  funext t; simp only [configuration_space.eval_weighted_homogeneous_scale, div_div]
theorem eval_weighted_scale_eq_self {ξ : ℝ} (hξ : 0 < ξ) : (exists_bounded_local_ideal_expansion : configuration_space N).eval_weighted_homogeneous_scale ξ = exists_bounded_local_ideal_expansion := by
  funext t; simp only [configuration_space.eval_weighted_homogeneous_scale, coefficient_order_condition.configuration_step_apply, div_nonpos_iff_of_pos hξ]
theorem map_add_eq_mul_1 {ξ : ℝ} (hξ : 0 < ξ) (x x' : configuration_space N) : (x.add x').eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).add (x'.eval_weighted_homogeneous_scale ξ) := by
  funext t; simp only [configuration_space.eval_weighted_homogeneous_scale, configuration_space.add, div_nonpos_iff_of_pos hξ]
theorem exists_uniform_ultrafilter_bound (g : Equiv.Perm (local_residue_space N)) (ξ : ℝ) (x : configuration_space N) :
    (x.eval_weighted_homogeneous_scale ξ).move g = (x.move g).eval_weighted_homogeneous_scale ξ := rfl
theorem move_add (g : Equiv.Perm (local_residue_space N)) (x x' : configuration_space N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [configuration_space.move, configuration_space.add]; split_ifs <;> simp only [RelationTerm.move_sup, RelationTerm.move_inf]
theorem move_base_configuration (g : Equiv.Perm (local_residue_space N)) : (exists_bounded_local_ideal_expansion : configuration_space N).move g = exists_bounded_local_ideal_expansion := by
  funext t; simp only [configuration_space.move, coefficient_order_condition.configuration_step_apply]; split_ifs <;> simp only [move_bot_1, move_top_1]
theorem move_map (g : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [configuration_space.move, configuration_space.F]; split_ifs <;> simp only [move_bot_1, move_top_1]
theorem FiniteLeftContinuousFiltration.local_test_iff_exists_nearby_root (h : x.FiniteLeftContinuousFiltration I) : x.lift 0 I = x := by
  rw [pow_mul_mod_by_monic]; simp only [sub_zero]; exact configuration_of_annulus_bound h
theorem FiniteLeftContinuousFiltration.lift_lift_1 (h : x.FiniteLeftContinuousFiltration I) (ϱ h_loc_11591 : ℝ) : (x.lift ϱ I).lift h_loc_11591 I = x.lift (ϱ + h_loc_11591) I := by
  rw [pow_mul_mod_by_monic h_loc_11591 I, pow_mul_mod_by_monic ϱ I x, pow_mul_mod_by_monic (ϱ + h_loc_11591) I x, configuration_of_terms_recovers_bound fun t => configuration_eval_condition x I _]
  congr 1; funext t; simp only [sub_sub, add_comm h_loc_11591 ϱ]
theorem lift_top_one : (finite_family_element ⊤ I).lift 1 I = (exists_bounded_local_ideal_expansion : configuration_space N) := by
  funext t
  simp only [configuration_space.lift, configuration_space.relative_differential_annulus_bound, configuration_space.finite_family_element, coefficient_order_condition.configuration_step_apply]
  split_ifs <;> first | (exfalso; linarith) | (simp [exceptional_inf_eq_bot]; done) |
    simpa using inf_sup_reconstruction (I := I) (Y := (⊤ : RelationTerm N)) le_top
theorem lift_add_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [relative_annulus_bound_inf h h' hd, pow_mul_mod_by_monic ϱ (I ∪ I'), configuration_of_terms_recovers_bound fun t => evaluation_condition_inf_union (configuration_eval_condition x I t) (configuration_eval_condition x' I' t),
    pow_mul_mod_by_monic ϱ I x, pow_mul_mod_by_monic ϱ I' x', configuration_inf_eq_union (fun t => configuration_eval_condition x I _) (fun t => configuration_eval_condition x' I' _) hd]
theorem eval_scale_lift {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : configuration_space N) :
    (x.lift ϱ I).eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [configuration_space.eval_weighted_homogeneous_scale, configuration_space.lift, configuration_space.relative_differential_annulus_bound, div_nonpos_iff_of_pos hξ, e]
theorem lift_move_eq_move_lift {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (ϱ : ℝ) (x : configuration_space N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [configuration_space.move, configuration_space.lift, configuration_space.relative_differential_annulus_bound]
  split_ifs <;> simp only [RelationTerm.move_inf, RelationTerm.move_sup, (Renaming.move_prefix_image hg).1, (Renaming.move_prefix_image hg).2]

def pol_100 {J : Type} (s : Finset J) (x : J → configuration_space N) : configuration_space N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem filtration_sum_empty {J : Type} (x : J → configuration_space N) : pol_100 ∅ x = exists_bounded_local_ideal_expansion := by
  funext t; simp only [pol_100, Finset.sup_empty, Finset.inf_empty, coefficient_order_condition.configuration_step_apply]
theorem configuration_sum_insert {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → configuration_space N) :
    pol_100 (insert j s) x = (x j).add (pol_100 s x) := by
  funext t; simp only [pol_100, configuration_space.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem disjoint_bi_union_of_pairwise {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem finite_filtration_sum_of_disjoint {J : Type} (s : Finset J) (x : J → configuration_space N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (pol_100 s x).FiniteLeftContinuousFiltration (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [filtration_sum_empty]; exact empty_configuration_filtration
  | insert j s hj ih =>
    rw [configuration_sum_insert, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (disjoint_bi_union_of_pairwise hj hd)
private theorem filtration_sum_congr {J : Type} {s : Finset J} {x y : J → configuration_space N} (h : ∀ j ∈ s, x j = y j) :
    pol_100 s x = pol_100 s y := by
  funext t; simp only [pol_100]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem weighted_sum_dvd_triples_le {J : Type} (s : Finset J) : pol_100 s (fun _ => (exists_bounded_local_ideal_expansion : configuration_space N)) = exists_bounded_local_ideal_expansion := by
  funext t; simp only [pol_100, coefficient_order_condition.configuration_step_apply]; split_ifs <;> simp
private theorem weighted_log_sum_bound {J : Type} (s : Finset J) (x : J → configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) :
    pol_100 s (fun j => (x j).eval_weighted_homogeneous_scale ξ) = (pol_100 s x).eval_weighted_homogeneous_scale ξ := by
  funext t; simp only [pol_100, configuration_space.eval_weighted_homogeneous_scale, div_nonpos_iff_of_pos hξ]
private theorem character_sum_measurable_bound {J : Type} (s : Finset J) (x y : J → configuration_space N) :
    pol_100 s (fun j => (x j).add (y j)) = (pol_100 s x).add (pol_100 s y) := by
  funext t; simp only [pol_100, configuration_space.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem weighted_scale_eval_commute (ξ coordinate_values : ℝ) (x : configuration_space N) : (x.eval_weighted_homogeneous_scale coordinate_values).eval_weighted_homogeneous_scale ξ = (x.eval_weighted_homogeneous_scale ξ).eval_weighted_homogeneous_scale coordinate_values := by
  rw [weighted_scale_mul_1, weighted_scale_mul_1, mul_comm]
private theorem exists_renaming_bi_union {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (local_residue_space N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → configuration_space N, (∀ j ∈ s, (x j).FiniteLeftContinuousFiltration (A j)) →
      pol_100 s (fun j => (x j).move (g j)) = (pol_100 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.tendsto_of_flat_valuation_transfer _, fun x _ => by rw [filtration_sum_empty, filtration_sum_empty, configuration_space.move_one]⟩
  | insert j s hj ih =>
    obtain ⟨g'', h_loc_24954, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := disjoint_bi_union_of_pairwise hj hd
    have h_ne_zero_181 := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (h_ne_zero_181.mono Finset.subset_union_left).mul (h_loc_24954.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := finite_filtration_sum_of_disjoint s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [configuration_sum_insert, configuration_sum_insert, e x fun i hi => hx i (by simp [hi]), configuration_space.move_mul, move_add,
      hxj.move_eq_self_of_support h_loc_24954 hdj.symm, move_add,
      (hS.move (Renaming.move_prefix_image h_loc_24954).1 (Renaming.move_prefix_image h_loc_24954).2).move_eq_self_of_support h_ne_zero_181 hdj]

end configuration_space

structure ConfigurationCone (Q : configuration_space N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.EventualResidueModel
  zero : Q configuration_space.exists_bounded_local_ideal_expansion
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.eval_weighted_homogeneous_scale ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → admissible_permutation g → Q (x.move g)
theorem configuration_chain_closed : ConfigurationCone (configuration_space.ProjectiveKobayashiChain : configuration_space N → Prop) where
  plus h := h.1
  zero := configuration_space.chain_of_power_series_evaluation (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.eval_weighted_homogeneous_scale hξ⟩, fun t ht =>
    h.2 _ ((FiniteConfigurations_3.div_nonpos_iff_of_pos hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [configuration_space.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [configuration_space.move, h.2 t ht, FiniteConfigurations_3.move_bot_1]⟩
theorem eventual_residue_model_closure : ConfigurationCone (configuration_space.EventualResidueModel : configuration_space N → Prop) where
  plus h := h
  zero := ⟨∅, configuration_space.empty_configuration_filtration⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.eval_weighted_homogeneous_scale hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace configuration_space
variable {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
def combine_configurations (l : List (configuration_space prime_measure_index)) : configuration_space prime_measure_index := l.foldr configuration_space.add configuration_space.exists_bounded_local_ideal_expansion
theorem of_fn_list_eq_univ_sum {n : ℕ} (x : Fin n → configuration_space prime_measure_index) : combine_configurations (List.ofFn x) = pol_100 Finset.univ x := by
  induction n with
  | zero => simp [combine_configurations, filtration_sum_empty]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (combine_configurations (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, configuration_sum_insert]
    congr 1; funext t; simp only [pol_100, Finset.sup_map, Finset.inf_map]; rfl
theorem FiniteLeftContinuousFiltration.nonempty_limit_model_reindex (h : x.FiniteLeftContinuousFiltration I) (c : ℕ) : (x.nonempty_limit_model_reindex c).FiniteLeftContinuousFiltration (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_configuration_permutation c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem limit_model_reindex_eq (c : ℕ) : (exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).nonempty_limit_model_reindex c = exists_bounded_local_ideal_expansion := by
  obtain ⟨g, -, -, h₃⟩ := exists_configuration_permutation c ∅
  rw [h₃ _ coefficient_order_condition.empty_configuration_filtration, move_base_configuration]
theorem reindex_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : configuration_space prime_measure_index) : (x.eval_weighted_homogeneous_scale ξ).nonempty_limit_model_reindex c = (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale ξ := by
  funext t; simp only [configuration_space.nonempty_limit_model_reindex, configuration_space.eval_weighted_homogeneous_scale, FiniteConfigurations_3.div_nonpos_iff_of_pos hξ]
theorem reindex_add_of_disjoint (c : ℕ) {I' : Finset prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    (x.add x').nonempty_limit_model_reindex c = (x.nonempty_limit_model_reindex c).add (x'.nonempty_limit_model_reindex c) := by
  obtain ⟨g, -, -, h₃⟩ := exists_configuration_permutation c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.finite_left_continuous_filtration_mono Finset.subset_union_left),
    h₃ _ (h'.finite_left_continuous_filtration_mono Finset.subset_union_right), move_add]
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
open configuration_space
variable {m : ℕ} (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}
private theorem weighted_norm_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem eventual_residue_models_of_filtrations (h : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) : (c.pow x).EventualResidueModel ∧ (configuration_space.combine_configurations (List.ofFn x)).EventualResidueModel := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [DisjointPrimeBlocks.pow, of_fn_list_eq_univ_sum]
    refine finite_filtration_sum_of_disjoint _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [of_fn_list_eq_univ_sum]
      exact (finite_filtration_sum_of_disjoint _ _ _ (fun k _ => (h j).move (c.mat_109 j k) (c.move_exceptional_integer j k))
        fun k _ k' _ hk => @c.linear_independence ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).eval_weighted_homogeneous_scale
          (c.weighted_norm_pos j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.linear_independence ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [of_fn_list_eq_univ_sum]; exact finite_filtration_sum_of_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.disjoint_span_image_1 hj
theorem pow_eq_combined_weight {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → configuration_space prime_measure_index) :
    c.pow (fun j => (x j).eval_weighted_homogeneous_scale ξ) = (c.pow x).eval_weighted_homogeneous_scale ξ ∧
      configuration_space.combine_configurations (List.ofFn fun j => (x j).eval_weighted_homogeneous_scale ξ) = (configuration_space.combine_configurations (List.ofFn x)).eval_weighted_homogeneous_scale ξ := by
  refine ⟨?_, by rw [of_fn_list_eq_univ_sum, of_fn_list_eq_univ_sum, weighted_log_sum_bound _ _ hξ]⟩
  simp only [DisjointPrimeBlocks.pow, of_fn_list_eq_univ_sum]
  rw [← weighted_log_sum_bound _ _ hξ]
  refine filtration_sum_congr fun j _ => ?_
  rw [weighted_scale_eval_commute ξ, ← weighted_log_sum_bound _ _ hξ]; rfl
theorem configuration_map_basepoint : c.pow (fun _ => configuration_space.exists_bounded_local_ideal_expansion) = configuration_space.exists_bounded_local_ideal_expansion ∧
    configuration_space.combine_configurations (List.ofFn fun _ : Fin m => configuration_space.exists_bounded_local_ideal_expansion) = configuration_space.exists_bounded_local_ideal_expansion := by
  refine ⟨?_, by rw [of_fn_list_eq_univ_sum, weighted_sum_dvd_triples_le]⟩
  simp only [DisjointPrimeBlocks.pow, of_fn_list_eq_univ_sum, move_base_configuration, weighted_sum_dvd_triples_le]
  rw [filtration_sum_congr fun j _ => eval_weighted_scale_eq_self (c.weighted_norm_pos j), weighted_sum_dvd_triples_le]
end DisjointPrimeBlocks

structure PositiveUnitWeights where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace PositiveUnitWeights
open configuration_space
variable (W : PositiveUnitWeights) {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}
def exists_ball_eventually_regular (x : configuration_space prime_measure_index) : configuration_space prime_measure_index := configuration_space.pol_100 W.s fun c => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c)
def extract_weighted_indices (I : Finset prime_measure_index) : Finset prime_measure_index := W.s.biUnion fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)
private theorem pairwise_disjoint_index_images (I : Finset prime_measure_index) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (prime_measure_index.initial_term_injective e).1.symm
theorem finite_filtration_bi_union (h : x.FiniteLeftContinuousFiltration I) : (W.exists_ball_eventually_regular x).FiniteLeftContinuousFiltration (W.extract_weighted_indices I) :=
  finite_filtration_sum_of_disjoint _ _ _ (fun c hc => (h.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc)) (W.pairwise_disjoint_index_images I)
theorem disjoint_singleton_of_level_ne (h : Disjoint I I') : Disjoint (W.extract_weighted_indices I) (W.extract_weighted_indices I') := by
  simp only [extract_weighted_indices, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((prime_measure_index.initial_term_injective e).2 ▸ hn')
theorem homogeneous_linear_eval_zero : W.exists_ball_eventually_regular configuration_space.exists_bounded_local_ideal_expansion = configuration_space.exists_bounded_local_ideal_expansion := by
  rw [exists_ball_eventually_regular, filtration_sum_congr fun c hc => by rw [limit_model_reindex_eq, eval_weighted_scale_eq_self (W.pos c hc)], weighted_sum_dvd_triples_le]
theorem regular_map_weighted_scale {ξ : ℝ} (hξ : 0 < ξ) (x : configuration_space prime_measure_index) : W.exists_ball_eventually_regular (x.eval_weighted_homogeneous_scale ξ) = (W.exists_ball_eventually_regular x).eval_weighted_homogeneous_scale ξ := by
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, ← weighted_log_sum_bound _ _ hξ]
  exact filtration_sum_congr fun c _ => by rw [reindex_scale c hξ, weighted_scale_eval_commute]
theorem regular_map_add (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    W.exists_ball_eventually_regular (x.add x') = (W.exists_ball_eventually_regular x).add (W.exists_ball_eventually_regular x') := by
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, exists_ball_eventually_regular, ← character_sum_measurable_bound]
  exact filtration_sum_congr fun c hc => by rw [reindex_add_of_disjoint c h h' hd, map_add_eq_mul_1 (W.pos c hc)]
theorem extend_algebraically_independent_coordinates {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I) :
    ∃ g', admissible_permutation g' ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → W.exists_ball_eventually_regular (x.move g) = (W.exists_ball_eventually_regular x).move g' := by
  choose e h₁ h₂ h₃ using fun c => exists_configuration_permutation c I
  obtain ⟨g', hg', he⟩ := exists_renaming_bi_union W.s _ (W.pairwise_disjoint_index_images I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => FiniteConfigurations_3.renaming_conj hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.move_prefix_image hg).1 (Renaming.move_prefix_image hg).2
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, ← he _ fun c hc => (hx.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.pos c hc)]
  refine filtration_sum_congr fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, exists_uniform_ultrafilter_bound, ← configuration_space.move_mul, ← configuration_space.move_mul, inv_mul_cancel_right]
end PositiveUnitWeights

end Ari_102
