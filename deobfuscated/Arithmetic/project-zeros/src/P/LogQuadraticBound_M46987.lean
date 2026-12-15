module
public import P.ExistsIterateCloseToConstant_M32518

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations_3
open coefficient_order_condition configuration_space

structure FiniteLeftStepFunction {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace FiniteLeftStepFunction
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : FiniteLeftStepFunction fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : FiniteLeftStepFunction f) (hg : FiniteLeftStepFunction g) (φ : α → β → γ) : FiniteLeftStepFunction fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : FiniteLeftStepFunction f) (φ : α → γ) : FiniteLeftStepFunction fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem mat_100 (c : ℝ) : FiniteLeftStepFunction fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem computable_ite {f' : ℝ → α} (hf : FiniteLeftStepFunction f) (hf' : FiniteLeftStepFunction f') (c : ℝ) : FiniteLeftStepFunction fun t => if t ≤ c then f t else f' t := by
  classical
  convert (mat_100 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : FiniteLeftStepFunction f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : FiniteLeftStepFunction fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem finite_left_step_locally_constant (hf : FiniteLeftStepFunction f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end FiniteLeftStepFunction

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {x x' : configuration_space N} {Y Y' : ℝ → RelationTerm N}

theorem filtration_is_finite_left_step (h : x.FiniteLeftContinuousFiltration I) : FiniteLeftStepFunction x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure IncreasingRelationPath (I : Finset N) (Y : ℝ → RelationTerm N) : Prop where
  concatenate_intervals : FiniteLeftStepFunction Y
  mono : Monotone Y
  on : ∀ t, (Y t).power_series_evaluation_condition I
  low : ∃ t, Y t ≤ exists_integral_tuple_of_valuation_bound I
  high : ∃ t, Y t = ⊤

def configuration_of_terms (I : Finset N) (Y : ℝ → RelationTerm N) : configuration_space N := fun t => if t ≤ 0 then Y t ⊓ exists_common_exceptional_integer I else Y t

private theorem finite_left_step_configuration (h : FiniteLeftStepFunction Y) : FiniteLeftStepFunction (configuration_of_terms I Y) :=
  FiniteLeftStepFunction.computable_ite (h.map (· ⊓ exists_common_exceptional_integer I)) h 0

theorem configuration_eval_condition (x : configuration_space N) (I : Finset N) (t : ℝ) : (x.relative_differential_annulus_bound I t).power_series_evaluation_condition I := le_sup_right

theorem configuration_of_terms_recovers_bound (h : ∀ t, (Y t).power_series_evaluation_condition I) : (configuration_of_terms I Y).relative_differential_annulus_bound I = Y := by
  funext t
  simp only [configuration_space.relative_differential_annulus_bound, configuration_of_terms]
  split_ifs
  exacts [inf_sup_reconstruction (h t), sup_eq_left.2 (h t)]

theorem configuration_of_annulus_bound (h : x.FiniteLeftContinuousFiltration I) : configuration_of_terms I (x.relative_differential_annulus_bound I) = x := by
  funext t
  simp only [configuration_of_terms]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem increasing_path_of_intervals (h : x.FiniteLeftContinuousFiltration I) : IncreasingRelationPath I (x.relative_differential_annulus_bound I) where
  concatenate_intervals := (filtration_is_finite_left_step h).map (· ⊔ exists_integral_tuple_of_valuation_bound I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := configuration_eval_condition x I
  low := h.low.imp fun t ht => show x t ⊔ exists_integral_tuple_of_valuation_bound I ≤ exists_integral_tuple_of_valuation_bound I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ exists_integral_tuple_of_valuation_bound I = ⊤ by rw [ht, top_sup_eq]

theorem IncreasingRelationPath.finite_filtration_move (h : IncreasingRelationPath I Y) : (configuration_of_terms I Y).FiniteLeftContinuousFiltration I where
  mono s t hst := by
    simp only [configuration_of_terms]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (finite_left_step_configuration h.concatenate_intervals).finite
  left := (finite_left_step_configuration h.concatenate_intervals).finite_left_step_locally_constant
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [configuration_of_terms, ite_eq_left (min_le_right t 0)] using
      inf_exceptional_eq_bot ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [configuration_of_terms, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [configuration_of_terms, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [configuration_of_terms_recovers_bound h.on, configuration_of_terms, ite_eq_left ht]

theorem IncreasingRelationPath.comp (h : IncreasingRelationPath I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    IncreasingRelationPath I fun t => Y (φ t) where
  concatenate_intervals := h.concatenate_intervals.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem IncreasingRelationPath.log_quadratic_bound (h : IncreasingRelationPath I Y) (h' : IncreasingRelationPath I' Y') : IncreasingRelationPath (I ∪ I') fun t => Y t ⊓ Y' t where
  concatenate_intervals := h.concatenate_intervals.map₂ h'.concatenate_intervals (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := evaluation_condition_inf_union (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      invariant_pair_approximation_iff.2 fun n hn => (Finset.mem_union.1 hn).elim (invariant_pair_approximation_iff.1 e.1 n) (invariant_pair_approximation_iff.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem relation_path_two_steps {Z : RelationTerm N} (h : Z.power_series_evaluation_condition I) (a b : ℝ) (hab : a ≤ b) :
    IncreasingRelationPath I fun t => if t ≤ a then exists_integral_tuple_of_valuation_bound I else if t ≤ b then Z else ⊤ where
  concatenate_intervals := (FiniteLeftStepFunction.const _).computable_ite ((FiniteLeftStepFunction.const _).computable_ite (FiniteLeftStepFunction.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show exists_integral_tuple_of_valuation_bound I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem eq_piecewise_filtration (Z : RelationTerm N) (I : Finset N) :
    F Z = configuration_of_terms I fun t => if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [configuration_space.F, configuration_of_terms]
  split_ifs <;> first | rfl | exact exceptional_inf_eq_bot.symm

theorem configuration_filtration_eq (Z : RelationTerm N) (I : Finset N) :
    finite_family_element Z I = configuration_of_terms I fun t => if t ≤ -1 then exists_integral_tuple_of_valuation_bound I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [configuration_space.finite_family_element, configuration_of_terms]
  split_ifs <;> first | rfl | exact exceptional_inf_eq_bot.symm | linarith

theorem pow_mul_mod_by_monic (ϱ : ℝ) (I : Finset N) (x : configuration_space N) : x.lift ϱ I = configuration_of_terms I fun t => x.relative_differential_annulus_bound I (t - ϱ) :=
  rfl

theorem div_nonpos_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem scale_configuration {ξ : ℝ} (hξ : 0 < ξ) : (configuration_of_terms I Y).eval_weighted_homogeneous_scale ξ = configuration_of_terms I fun t => Y (t / ξ) := by
  funext t
  simp only [configuration_space.eval_weighted_homogeneous_scale, configuration_of_terms, div_nonpos_iff_of_pos hξ]

theorem configuration_inf_eq_union (h : ∀ t, (Y t).power_series_evaluation_condition I) (h' : ∀ t, (Y' t).power_series_evaluation_condition I') (hd : Disjoint I I') :
    (configuration_of_terms I Y).add (configuration_of_terms I' Y') = configuration_of_terms (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [configuration_space.add, configuration_of_terms]
  split_ifs
  exacts [exceptional_subspace_union (h t) (h' t) hd, rfl]

theorem configuration_move {g : Equiv.Perm (local_residue_space N)} (h : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I') :
    (configuration_of_terms I Y).move g = configuration_of_terms I' fun t => (Y t).move g := by
  funext t
  simp only [configuration_space.move, configuration_of_terms]
  split_ifs
  exacts [by rw [← h]; exact (relation_term_order_iso g).map_inf _ _, rfl]

theorem IncreasingRelationPath.move (h : IncreasingRelationPath I Y) {g : Equiv.Perm (local_residue_space N)} (hg : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I') :
    IncreasingRelationPath I' fun t => (Y t).move g where
  concatenate_intervals := h.concatenate_intervals.map (RelationTerm.move g)
  mono := (monotone_move g).comp h.mono
  on t := show exists_integral_tuple_of_valuation_bound I' ≤ _ by rw [← hg]; exact monotone_move g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact monotone_move g ht
  high := h.high.imp fun t ht => by rw [ht, move_top_1]

theorem relative_annulus_bound_inf (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    x.add x' = configuration_of_terms (I ∪ I') fun t => x.relative_differential_annulus_bound I t ⊓ x'.relative_differential_annulus_bound I' t :=
  by rw [← configuration_inf_eq_union (configuration_eval_condition x I) (configuration_eval_condition x' I') hd, configuration_of_annulus_bound h, configuration_of_annulus_bound h']

theorem finite_filtration_inter (h : x.FiniteLeftContinuousFiltration I) (h' : x.FiniteLeftContinuousFiltration I') : x.FiniteLeftContinuousFiltration (I ∩ I') :=
  { h with
    pos := fun t ht => power_series_evaluation_inter (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (blo_104 : x.FiniteLeftContinuousFiltration J) : relation_supported_on J (x t) ∧ x t ≤ exists_common_exceptional_integer J := by
        rw [blo_104.neg t ht]; exact ⟨supported_on_inf_exceptional (configuration_eval_condition x J t), inf_le_right⟩
      exact ((b h).1.intertwining_of_right_inverse (b h').1).supported_eq_sup_inf (le_exceptional_inter (b h).2 (b h').2) }

end Ari_102.FiniteConfigurations_3
