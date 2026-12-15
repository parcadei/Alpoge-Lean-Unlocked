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
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : FiniteLeftStepFunction f) (hg : FiniteLeftStepFunction g) (φ : α → β → γ) : FiniteLeftStepFunction fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : FiniteLeftStepFunction f) (φ : α → γ) : FiniteLeftStepFunction fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem mat_100 (c : ℝ) : FiniteLeftStepFunction fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem computable_ite {f' : ℝ → α} (hf : FiniteLeftStepFunction f) (hf' : FiniteLeftStepFunction f') (c : ℝ) : FiniteLeftStepFunction fun t => if t ≤ c then f t else f' t := by
  classical
  convert (mat_100 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : FiniteLeftStepFunction f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : FiniteLeftStepFunction fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem finite_left_step_locally_constant (hf : FiniteLeftStepFunction f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end FiniteLeftStepFunction

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {x x' : configuration_space N} {Y Y' : ℝ → RelationTerm N}

theorem filtration_is_finite_left_step (h : x.FiniteLeftContinuousFiltration I) : FiniteLeftStepFunction x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure IncreasingRelationPath (I : Finset N) (Y : ℝ → RelationTerm N) : Prop where
  concatenate_intervals : FiniteLeftStepFunction Y
  mono : Monotone Y
  on : ∀ t, (Y t).power_series_evaluation_condition I
  low : ∃ t, Y t ≤ exists_integral_tuple_of_valuation_bound I
  high : ∃ t, Y t = ⊤

def configuration_of_terms (I : Finset N) (Y : ℝ → RelationTerm N) : configuration_space N := fun t => if t ≤ 0 then Y t ⊓ exists_common_exceptional_integer I else Y t

theorem configuration_eval_condition (x : configuration_space N) (I : Finset N) (t : ℝ) : (x.relative_differential_annulus_bound I t).power_series_evaluation_condition I := le_sup_right

theorem configuration_of_terms_recovers_bound (h : ∀ t, (Y t).power_series_evaluation_condition I) : (configuration_of_terms I Y).relative_differential_annulus_bound I = Y := by
  funext t
  rw [configuration_space.relative_differential_annulus_bound, configuration_of_terms]
  split_ifs
  exacts [inf_sup_reconstruction (h t), sup_eq_left.2 (h t)]

theorem configuration_of_annulus_bound (h : x.FiniteLeftContinuousFiltration I) : configuration_of_terms I (x.relative_differential_annulus_bound I) = x := by
  funext t
  rw [configuration_of_terms]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem increasing_path_of_intervals (h : x.FiniteLeftContinuousFiltration I) : IncreasingRelationPath I (x.relative_differential_annulus_bound I) where
  concatenate_intervals := (filtration_is_finite_left_step h).map (· ⊔ exists_integral_tuple_of_valuation_bound I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := configuration_eval_condition x I
  low := h.low.imp fun t ht => by rw [configuration_space.relative_differential_annulus_bound, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [configuration_space.relative_differential_annulus_bound, ht, top_sup_eq]

theorem IncreasingRelationPath.finite_filtration_move (h : IncreasingRelationPath I Y) : (configuration_of_terms I Y).FiniteLeftContinuousFiltration I := by
  have concatenate_intervals : FiniteLeftStepFunction (configuration_of_terms I Y) := (h.concatenate_intervals.map (· ⊓ exists_common_exceptional_integer I)).computable_ite h.concatenate_intervals 0
  refine ⟨fun s t st => ?_, concatenate_intervals.finite, concatenate_intervals.finite_left_step_locally_constant, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [configuration_of_terms, configuration_of_terms]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (inf_exceptional_eq_bot ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [configuration_of_terms, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [configuration_of_terms_recovers_bound h.on, configuration_of_terms, ite_eq_left ht]

theorem IncreasingRelationPath.comp (h : IncreasingRelationPath I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    IncreasingRelationPath I fun t => Y (φ t) :=
  ⟨h.concatenate_intervals.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem IncreasingRelationPath.log_quadratic_bound (h : IncreasingRelationPath I Y) (h' : IncreasingRelationPath I' Y') : IncreasingRelationPath (I ∪ I') fun t => Y t ⊓ Y' t where
  concatenate_intervals := h.concatenate_intervals.map₂ h'.concatenate_intervals (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := evaluation_condition_inf_union (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [invariant_pair_approximation_iff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      invariant_pair_approximation_iff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem relation_path_two_steps {Z : RelationTerm N} (h : Z.power_series_evaluation_condition I) (a b : ℝ) (hab : a ≤ b) :
    IncreasingRelationPath I fun t => if t ≤ a then exists_integral_tuple_of_valuation_bound I else if t ≤ b then Z else ⊤ where
  concatenate_intervals := (FiniteLeftStepFunction.const _).computable_ite ((FiniteLeftStepFunction.const _).computable_ite (FiniteLeftStepFunction.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem eq_piecewise_filtration (Z : RelationTerm N) (I : Finset N) :
    F Z = configuration_of_terms I fun t => if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, configuration_of_terms]
  split_ifs
  exacts [exceptional_inf_eq_bot.symm, rfl, rfl]

theorem configuration_filtration_eq (Z : RelationTerm N) (I : Finset N) :
    finite_family_element Z I = configuration_of_terms I fun t => if t ≤ -1 then exists_integral_tuple_of_valuation_bound I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [finite_family_element, configuration_of_terms]
  split_ifs
  exacts [exceptional_inf_eq_bot.symm, by exfalso; linarith, rfl, rfl]

theorem pow_mul_mod_by_monic (ϱ : ℝ) (I : Finset N) (x : configuration_space N) : x.lift ϱ I = configuration_of_terms I fun t => x.relative_differential_annulus_bound I (t - ϱ) := rfl

theorem div_nonpos_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem scale_configuration {ξ : ℝ} (hξ : 0 < ξ) : (configuration_of_terms I Y).eval_weighted_homogeneous_scale ξ = configuration_of_terms I fun t => Y (t / ξ) := by
  funext t
  simp only [eval_weighted_homogeneous_scale, configuration_of_terms, div_nonpos_iff_of_pos hξ]

theorem configuration_inf_eq_union (h : ∀ t, (Y t).power_series_evaluation_condition I) (h' : ∀ t, (Y' t).power_series_evaluation_condition I') (hd : Disjoint I I') :
    (configuration_of_terms I Y).add (configuration_of_terms I' Y') = configuration_of_terms (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, configuration_of_terms]
  split_ifs
  exacts [exceptional_subspace_union (h t) (h' t) hd, rfl]

theorem configuration_move {g : Equiv.Perm (local_residue_space N)} (h : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I') :
    (configuration_of_terms I Y).move g = configuration_of_terms I' fun t => (Y t).move g := by
  funext t
  simp only [configuration_space.move, configuration_of_terms]
  split_ifs
  exacts [by rw [RelationTerm.move_inf, h], rfl]

theorem IncreasingRelationPath.move (h : IncreasingRelationPath I Y) {g : Equiv.Perm (local_residue_space N)} (hg : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I') :
    IncreasingRelationPath I' fun t => (Y t).move g where
  concatenate_intervals := h.concatenate_intervals.map _
  mono := (monotone_move g).comp h.mono
  on t := hg.ge.trans (monotone_move g (h.on t))
  low := h.low.imp fun _ ht => (monotone_move g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, move_top_1]

theorem relative_annulus_bound_inf (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    x.add x' = configuration_of_terms (I ∪ I') fun t => x.relative_differential_annulus_bound I t ⊓ x'.relative_differential_annulus_bound I' t := by
  rw [← configuration_inf_eq_union (configuration_eval_condition x I) (configuration_eval_condition x' I') hd, configuration_of_annulus_bound h, configuration_of_annulus_bound h']

theorem finite_filtration_inter (h : x.FiniteLeftContinuousFiltration I) (h' : x.FiniteLeftContinuousFiltration I') : x.FiniteLeftContinuousFiltration (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => power_series_evaluation_inter (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have h_loc_4344 : ∀ {J}, x.FiniteLeftContinuousFiltration J → relation_supported_on J (x t) := fun blo_104 => blo_104.neg t ht ▸ supported_on_inf_exceptional (configuration_eval_condition x _ t)
  exact ((h_loc_4344 h).intertwining_of_right_inverse (h_loc_4344 h')).supported_eq_sup_inf
    (le_exceptional_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end Ari_102.FiniteConfigurations_3
