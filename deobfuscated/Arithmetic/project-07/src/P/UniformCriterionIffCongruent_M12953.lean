module

public import P.ProjectiveImageCriterion_M17294

@[expose] public section

noncomputable section
namespace Ari_102
namespace coefficient_order_condition
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem invariant_pair_approximation_iff {ω ω' : local_residue_space N} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem uniform_criterion_iff_congruent {ω ω' : local_residue_space N} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem finite_index_bound_antitone (h : I ⊆ I') : exists_integral_tuple_of_valuation_bound I' ≤ exists_integral_tuple_of_valuation_bound I :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => invariant_pair_approximation_iff.1 e n (h hn)

omit [DecidableEq N] in
theorem exceptional_integer_mono (h : I ⊆ I') : exists_common_exceptional_integer I ≤ exists_common_exceptional_integer I' :=
  fun _ _ e => uniform_criterion_iff_congruent.2 fun n hn => uniform_criterion_iff_congruent.1 e n fun hn' => hn (h hn')

theorem exceptional_index_le_complement_bound : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound (I' \ I) :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.mem_sdiff.1 hn).2

theorem exceptional_inf_le : exists_integral_tuple_of_valuation_bound (I' \ I) ⊓ exists_common_exceptional_integer I' ≤ exists_common_exceptional_integer I := by
  intro ω ω' e
  refine uniform_criterion_iff_congruent.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact invariant_pair_approximation_iff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact uniform_criterion_iff_congruent.1 e.2 n hn'

theorem finite_left_continuous_filtration_mono_1 {x : configuration_space N} (hx : x.FiniteLeftContinuousFiltration I) (h : I ⊆ I') : x.FiniteLeftContinuousFiltration I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (finite_index_bound_antitone h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ exists_common_exceptional_integer I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (exceptional_integer_mono h))) ?_
    have h₁ : x.relative_differential_annulus_bound I' t ≤ x.relative_differential_annulus_bound I t := sup_le_sup_left (finite_index_bound_antitone h) _
    have h₂ : x.relative_differential_annulus_bound I' t ≤ exists_integral_tuple_of_valuation_bound (I' \ I) :=
      sup_le (hoff.trans exceptional_index_le_complement_bound) (finite_index_bound_antitone Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans exceptional_inf_le)

omit [DecidableEq N] in
theorem renaming_mono {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => exceptional_integer_mono h (hg.1 ω), fun ω ω' e => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact invariant_pair_approximation_iff.1 (hg.2 ω ω' (finite_index_bound_antitone h e)) n hn'
  · rw [uniform_criterion_iff_congruent.1 (hg.1 ω) n hn', uniform_criterion_iff_congruent.1 (hg.1 ω') n hn', invariant_pair_approximation_iff.1 e n hn]

omit [DecidableEq N] in
theorem move_iff_1 {g : Equiv.Perm (local_residue_space N)} {Y : RelationTerm N} {a b : local_residue_space N} :
    RelationTerm.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move (g : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : RelationTerm.move g.symm (RelationTerm.move g Y) = Y := by
  ext a b
  rw [move_iff_1, move_iff_1, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem monotone_move (g : Equiv.Perm (local_residue_space N)) : Monotone (RelationTerm.move g) := fun _ _ h _ _ e => h e

def relation_term_order_iso (g : Equiv.Perm (local_residue_space N)) : RelationTerm N ≃o RelationTerm N :=
  Equiv.toOrderIso ⟨RelationTerm.move g, RelationTerm.move g.symm, move_symm_move g, move_symm_move g.symm⟩
    (monotone_move g) (monotone_move g.symm)

omit [DecidableEq N] in
theorem integral_tuple_fixed {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    relation_term_order_iso g (exists_integral_tuple_of_valuation_bound I) = exists_integral_tuple_of_valuation_bound I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem relation_order_iso_fixes_exceptional_index {g : Equiv.Perm (local_residue_space N)} (hg' : Renaming g.symm I) : relation_term_order_iso g (exists_common_exceptional_integer I) = exists_common_exceptional_integer I := by
  ext a b
  exact ⟨fun e => (exists_common_exceptional_integer I).trans ((exists_common_exceptional_integer I).symm (hg'.1 a)) ((exists_common_exceptional_integer I).trans e (hg'.1 b)),
    fun e => (exists_common_exceptional_integer I).trans (hg'.1 a) ((exists_common_exceptional_integer I).trans e ((exists_common_exceptional_integer I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem filtration_move {x : configuration_space N} (hx : x.FiniteLeftContinuousFiltration I) {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).FiniteLeftContinuousFiltration I where
  mono := (relation_term_order_iso g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (relation_term_order_iso g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (RelationTerm.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (relation_term_order_iso g) h).trans (relation_term_order_iso g).map_bot
  high := hx.high.imp fun _ h => (congrArg (relation_term_order_iso g) h).trans (relation_term_order_iso g).map_top
  pos t ht := (integral_tuple_fixed hg hg').ge.trans ((relation_term_order_iso g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (relation_term_order_iso g) (hx.neg t ht)
    rwa [configuration_space.relative_differential_annulus_bound, map_inf, map_sup, integral_tuple_fixed hg hg', relation_order_iso_fixes_exceptional_index hg'] at this

theorem eventual_residue_model_move_1 {x : configuration_space N} (hx : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g)
    (hg' : admissible_permutation g.symm) : (x.move g).EventualResidueModel := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', filtration_move (finite_left_continuous_filtration_mono_1 hx ?_) (renaming_mono hg ?_) (renaming_mono hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem valuation_bound_empty_eq_top : exists_integral_tuple_of_valuation_bound (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => invariant_pair_approximation_iff.2 (by simp)

omit [DecidableEq N] in
theorem exceptional_empty : exists_common_exceptional_integer (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => uniform_criterion_iff_congruent.1 e n (by simp)

omit [DecidableEq N] in
theorem configuration_step_apply (t : ℝ) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F]

omit [DecidableEq N] in
theorem empty_configuration_filtration : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space N).FiniteLeftContinuousFiltration ∅ where
  mono s t h := by
    rw [configuration_step_apply, configuration_step_apply]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [configuration_step_apply]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [configuration_step_apply, configuration_step_apply, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [configuration_step_apply, configuration_step_apply, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [configuration_step_apply]⟩
  high := ⟨1, by simp [configuration_step_apply]⟩
  pos t ht := by rw [RelationTerm.power_series_evaluation_condition, configuration_step_apply, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [exceptional_empty, configuration_step_apply, ite_eq_left ht, inf_bot_eq]

end coefficient_order_condition
end Ari_102
