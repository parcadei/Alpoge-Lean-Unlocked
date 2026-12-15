module
public import P.ExistsResidueSpecialization_M85227
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations_3
open coefficient_order_condition
set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : RelationTerm N}

def exists_iterate_close_to_constant (I : Finset N) (a b : local_residue_space N) : local_residue_space N := fun n => if n ∈ I then b n else a n

theorem iterate_relation_right (a b : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_iterate_close_to_constant I a b) b := invariant_pair_approximation_iff.2 fun _ hn => ite_eq_left hn
theorem exists_common_exceptional_integer_1 (a b : local_residue_space N) : exists_common_exceptional_integer I a (exists_iterate_close_to_constant I a b) := uniform_criterion_iff_congruent.2 fun _ hn => (ite_eq_right
    hn).symm

theorem iterate_eq_of_common_exception {a b : local_residue_space N} (h : exists_common_exceptional_integer I a b) : exists_iterate_close_to_constant I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [exists_iterate_close_to_constant, hn, uniform_criterion_iff_congruent.1 h n]

theorem residue_iterate_congr (c : local_residue_space N) {a b : local_residue_space N} (h : exists_integral_tuple_of_valuation_bound I a b) : exists_iterate_close_to_constant I c a = exists_iterate_close_to_constant I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [exists_iterate_close_to_constant, hn, invariant_pair_approximation_iff.1 h n]

theorem coordinate_update_inter (c a : local_residue_space N) : exists_iterate_close_to_constant I' c (exists_iterate_close_to_constant I c a) = exists_iterate_close_to_constant (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [exists_iterate_close_to_constant, h₁, h₂]

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I I') : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound I' :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

theorem exceptional_inf_eq_bot : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then invariant_pair_approximation_iff.1 e.1 n hn else uniform_criterion_iff_congruent.1 e.2 n hn

theorem inf_exceptional_eq_bot (h : Y ≤ exists_integral_tuple_of_valuation_bound I) : Y ⊓ exists_common_exceptional_integer I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans exceptional_inf_eq_bot.le)

theorem power_series_evaluation_condition_mono (h : Y.power_series_evaluation_condition I) (le : I ⊆ I') : Y.power_series_evaluation_condition I' := (finite_index_bound_antitone le).trans h

theorem evaluation_condition_inf_union (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I') : (Y ⊓ Y').power_series_evaluation_condition (I ∪ I') :=
  le_inf (power_series_evaluation_condition_mono h Finset.subset_union_left) (power_series_evaluation_condition_mono h' Finset.subset_union_right)

theorem power_series_evaluation_inter (h : Y.power_series_evaluation_condition I) (h' : Y.power_series_evaluation_condition I') : Y.power_series_evaluation_condition (I ∩ I') := fun a b e =>
  Y.trans (h' (invariant_pair_approximation_iff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [exists_iterate_close_to_constant, hI, hn, invariant_pair_approximation_iff.1 e
      n]))
    (h (iterate_relation_right a b))

theorem inf_sup_reconstruction (h : Y.power_series_evaluation_condition I) : Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I).trans
    (le_sup_left (a := Y ⊓ exists_common_exceptional_integer I) ⟨Y.trans e (Y.symm (h (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩)
    (le_sup_right (b := exists_integral_tuple_of_valuation_bound I) (iterate_relation_right a b))

theorem exceptional_subspace_union (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I') (hd : Disjoint I I') :
    Y ⊓ exists_common_exceptional_integer I ⊔ Y' ⊓ exists_common_exceptional_integer I' = Y ⊓ Y' ⊓ exists_common_exceptional_integer (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((exceptional_integer_le_of_disjoint
      hd).trans h')))
    (inf_le_right.trans (exceptional_integer_mono Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((exceptional_integer_le_of_disjoint hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (exceptional_integer_mono Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨split_variable_equiv, eY'⟩, sum_range_double_even_odd⟩ := e
  have h_loc_2334 : exists_integral_tuple_of_valuation_bound I' (exists_iterate_close_to_constant I a b) a := invariant_pair_approximation_iff.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : exists_common_exceptional_integer I' (exists_iterate_close_to_constant I a b) b :=
    uniform_criterion_iff_congruent.2 fun n hn => by by_cases hI : n ∈ I <;> simp [exists_iterate_close_to_constant, hI, hn, uniform_criterion_iff_congruent.1 sum_range_double_even_odd n]
  exact (Y ⊓ exists_common_exceptional_integer I ⊔ Y' ⊓ exists_common_exceptional_integer I').trans
    (le_sup_left (a := Y ⊓ exists_common_exceptional_integer I) ⟨Y.trans split_variable_equiv (Y.symm (h (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩)
    (le_sup_right (b := Y' ⊓ exists_common_exceptional_integer I') ⟨Y'.trans (h' h_loc_2334) eY', hcb⟩)

def relation_supported_on (I : Finset N) (Z : RelationTerm N) : Prop := ∀ c a b, Z a b → Z (exists_iterate_close_to_constant I c a) (exists_iterate_close_to_constant I c b)

theorem supported_on_inf_exceptional (h : Y.power_series_evaluation_condition I) : relation_supported_on I (Y ⊓ exists_common_exceptional_integer I) := fun c a b e =>
  ⟨Y.trans (h (iterate_relation_right c a)) (Y.trans e.1 (Y.symm (h (iterate_relation_right c b)))),
    uniform_criterion_iff_congruent.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem relation_supported_on.intertwining_of_right_inverse (h : relation_supported_on I Z) (h' : relation_supported_on I' Z) : relation_supported_on (I ∩ I') Z := fun c a b e => by
  rw [← coordinate_update_inter, ← coordinate_update_inter]
  exact h' c _ _ (h c a b e)

theorem relation_supported_on.supported_eq_sup_inf (h : relation_supported_on I Z) (le : Z ≤ exists_common_exceptional_integer I) : Z = (Z ⊔ exists_integral_tuple_of_valuation_bound I) ⊓ exists_common_exceptional_integer I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := exists_integral_tuple_of_valuation_bound I) (c := Setoid.comap (exists_iterate_close_to_constant I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (exists_iterate_close_to_constant I a x) (exists_iterate_close_to_constant I a y); rw [residue_iterate_congr a e']) e.1
  change Z (exists_iterate_close_to_constant I a a) (exists_iterate_close_to_constant I a b) at this
  rwa [iterate_eq_of_common_exception ((exists_common_exceptional_integer I).refl' a), iterate_eq_of_common_exception e.2] at this

theorem le_exceptional_inter (h : Z ≤ exists_common_exceptional_integer I) (h' : Z ≤ exists_common_exceptional_integer I') : Z ≤ exists_common_exceptional_integer (I ∩ I') := fun _ _ e =>
  uniform_criterion_iff_congruent.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [uniform_criterion_iff_congruent.1 (h e) n hn, uniform_criterion_iff_congruent.1 (h' e) n hn]

theorem move_bot_1 (g : Equiv.Perm (local_residue_space N)) : (⊥ : RelationTerm N).move g = ⊥ := (relation_term_order_iso g).map_bot
theorem move_top_1 (g : Equiv.Perm (local_residue_space N)) : (⊤ : RelationTerm N).move g = ⊤ := (relation_term_order_iso g).map_top

private theorem exceptional_relation_map {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : local_residue_space N} (e : exists_common_exceptional_integer I' x y) : exists_common_exceptional_integer I' (g x) (g y) := uniform_criterion_iff_congruent.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact invariant_pair_approximation_iff.1 (hg.2 x y (invariant_pair_approximation_iff.2 fun m hm => uniform_criterion_iff_congruent.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [uniform_criterion_iff_congruent.1 (hg.1 x) n hI, uniform_criterion_iff_congruent.1 (hg.1 y) n hI]
    exact uniform_criterion_iff_congruent.1 e n hn

theorem move_exceptional_integer_of_disjoint {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (exists_common_exceptional_integer I').move g = exists_common_exceptional_integer I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using exceptional_relation_map hg hd e,
    fun e => exceptional_relation_map hg.exi_104 hd e⟩

theorem renaming_conj {g r : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (h₁ : (exists_integral_tuple_of_valuation_bound I).move r = exists_integral_tuple_of_valuation_bound
    I')
    (h₂ : (exists_common_exceptional_integer I).move r = exists_common_exceptional_integer I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change exists_common_exceptional_integer I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change exists_integral_tuple_of_valuation_bound I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end Ari_102.FiniteConfigurations_3
