module

public import P.ProjectiveImageCriterion_M17294

@[expose] public section

noncomputable section
namespace Ari_102
namespace coefficient_order_condition
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem invariant_pair_approximation_iff {ω ω' : local_residue_space N} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem uniform_criterion_iff_congruent {ω ω' : local_residue_space N} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem finite_index_bound_antitone (h : I ⊆ I') : exists_integral_tuple_of_valuation_bound I' ≤ exists_integral_tuple_of_valuation_bound I :=
  fun _ _ hw => invariant_pair_approximation_iff.2 fun n hn => invariant_pair_approximation_iff.1 hw n (h hn)

omit [DecidableEq N] in
theorem exceptional_integer_mono (h : I ⊆ I') : exists_common_exceptional_integer I ≤ exists_common_exceptional_integer I' :=
  fun _ _ hw => uniform_criterion_iff_congruent.2 fun n hn => uniform_criterion_iff_congruent.1 hw n fun hI => hn (h hI)

theorem exceptional_index_le_complement_bound : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound (I' \ I) :=
  fun _ _ hw => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 hw n (Finset.mem_sdiff.1 hn).2

theorem exceptional_inf_le : exists_integral_tuple_of_valuation_bound (I' \ I) ⊓ exists_common_exceptional_integer I' ≤ exists_common_exceptional_integer I := fun _ _ hw =>
  uniform_criterion_iff_congruent.2 fun n hn => if hn' : n ∈ I' then invariant_pair_approximation_iff.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else uniform_criterion_iff_congruent.1 hw.2 n hn'

theorem finite_left_continuous_filtration_mono_1 {x : configuration_space N} (hx : x.FiniteLeftContinuousFiltration I) (h : I ⊆ I') : x.FiniteLeftContinuousFiltration I' :=
  { hx with
    pos t ht := (finite_index_bound_antitone h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ exists_common_exceptional_integer I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (exceptional_integer_mono h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (finite_index_bound_antitone h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans exceptional_index_le_complement_bound)
          (finite_index_bound_antitone Finset.sdiff_subset))).trans exceptional_inf_le }

omit [DecidableEq N] in
theorem renaming_mono {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => exceptional_integer_mono h (hg.1 ω), fun ω ω' hw => invariant_pair_approximation_iff.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => invariant_pair_approximation_iff.1 (hg.2 ω ω' (finite_index_bound_antitone h hw)) n hI) fun hI =>
    (uniform_criterion_iff_congruent.1 (hg.1 ω) n hI).trans ((invariant_pair_approximation_iff.1 hw n hn).trans (uniform_criterion_iff_congruent.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem move_iff_1 {g : Equiv.Perm (local_residue_space N)} {Y : RelationTerm N} {a b : local_residue_space N} :
    RelationTerm.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move (g : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) :
    RelationTerm.move g.symm (RelationTerm.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [move_iff_1]

omit [DecidableEq N] in
theorem monotone_move (g : Equiv.Perm (local_residue_space N)) : Monotone (RelationTerm.move g) :=
  fun _ _ h _ _ hab => h hab

def relation_term_order_iso (g : Equiv.Perm (local_residue_space N)) : RelationTerm N ≃o RelationTerm N :=
  Equiv.toOrderIso ⟨RelationTerm.move g, RelationTerm.move g.symm, move_symm_move g, move_symm_move g.symm⟩
    (monotone_move g) (monotone_move g.symm)

omit [DecidableEq N] in
theorem integral_tuple_fixed {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    relation_term_order_iso g (exists_integral_tuple_of_valuation_bound I) = exists_integral_tuple_of_valuation_bound I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem relation_order_iso_fixes_exceptional_index {g : Equiv.Perm (local_residue_space N)} (hg' : Renaming g.symm I) :
    relation_term_order_iso g (exists_common_exceptional_integer I) = exists_common_exceptional_integer I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem filtration_move {x : configuration_space N} (hx : x.FiniteLeftContinuousFiltration I) {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).FiniteLeftContinuousFiltration I where
  mono := (monotone_move g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (RelationTerm.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (RelationTerm.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (relation_term_order_iso g) ht).trans (relation_term_order_iso g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (relation_term_order_iso g) ht).trans (relation_term_order_iso g).map_top
  pos t ht := (integral_tuple_fixed hg hg').symm.le.trans ((relation_term_order_iso g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (relation_term_order_iso g) (hx.neg t ht)
    simp only [configuration_space.relative_differential_annulus_bound, OrderIso.map_inf, OrderIso.map_sup, integral_tuple_fixed hg hg',
      relation_order_iso_fixes_exceptional_index hg'] at e
    exact e

theorem eventual_residue_model_move_1 {x : configuration_space N} (hx : x.EventualResidueModel) {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g)
    (hg' : admissible_permutation g.symm) : (x.move g).EventualResidueModel := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, blo_104⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, filtration_move (finite_left_continuous_filtration_mono_1 hI ?_) (renaming_mono blo_104 ?_) (renaming_mono hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem valuation_bound_empty_eq_top : exists_integral_tuple_of_valuation_bound (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => invariant_pair_approximation_iff.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem exceptional_empty : exists_common_exceptional_integer (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => uniform_criterion_iff_congruent.1 h n (by simp)

omit [DecidableEq N] in
theorem configuration_step_apply (t : ℝ) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F]

omit [DecidableEq N] in
theorem empty_configuration_filtration : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space N).FiniteLeftContinuousFiltration ∅ where
  mono s t hst := by
    rw [configuration_step_apply, configuration_step_apply]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (RelationTerm N))).subset
    (Set.range_subset_iff.2 fun t => by rw [configuration_step_apply]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [configuration_step_apply, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [configuration_step_apply, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [configuration_step_apply]⟩
  high := ⟨1, by simp [configuration_step_apply]⟩
  pos t ht := by simp [RelationTerm.power_series_evaluation_condition, configuration_step_apply, not_le.2 ht]
  neg t ht := by simp [configuration_space.relative_differential_annulus_bound, configuration_step_apply, ht, exceptional_empty]

end coefficient_order_condition
end Ari_102
