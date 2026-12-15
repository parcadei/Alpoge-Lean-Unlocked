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
theorem exists_common_exceptional_integer_1 (a b : local_residue_space N) : exists_common_exceptional_integer I a (exists_iterate_close_to_constant I a b) := uniform_criterion_iff_congruent.2 fun _ hn => (ite_eq_right hn).symm

theorem iterate_eq_of_common_exception {a b : local_residue_space N} (h : exists_common_exceptional_integer I a b) : exists_iterate_close_to_constant I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (uniform_criterion_iff_congruent.1 h n hn)]

theorem residue_iterate_congr (c : local_residue_space N) {a b : local_residue_space N} (h : exists_integral_tuple_of_valuation_bound I a b) : exists_iterate_close_to_constant I c a = exists_iterate_close_to_constant I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [exists_iterate_close_to_constant, hn, ite_true, invariant_pair_approximation_iff.1 h n hn]
  · simp only [exists_iterate_close_to_constant, hn, ite_false]

theorem coordinate_update_inter (c a : local_residue_space N) : exists_iterate_close_to_constant I' c (exists_iterate_close_to_constant I c a) = exists_iterate_close_to_constant (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [exists_iterate_close_to_constant, hn, hn']

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I I') : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound I' :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

theorem exceptional_inf_eq_bot : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [invariant_pair_approximation_iff.1 e.1 n hn, uniform_criterion_iff_congruent.1 e.2 n hn]

theorem inf_exceptional_eq_bot (h : Y ≤ exists_integral_tuple_of_valuation_bound I) : Y ⊓ exists_common_exceptional_integer I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans exceptional_inf_eq_bot.le)

theorem power_series_evaluation_condition_mono (h : Y.power_series_evaluation_condition I) (le : I ⊆ I') : Y.power_series_evaluation_condition I' := (finite_index_bound_antitone le).trans h

theorem evaluation_condition_inf_union (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I') : (Y ⊓ Y').power_series_evaluation_condition (I ∪ I') :=
  le_inf (power_series_evaluation_condition_mono h Finset.subset_union_left) (power_series_evaluation_condition_mono h' Finset.subset_union_right)

theorem power_series_evaluation_inter (h : Y.power_series_evaluation_condition I) (h' : Y.power_series_evaluation_condition I') : Y.power_series_evaluation_condition (I ∩ I') := fun a b e =>
  Y.trans (h' (invariant_pair_approximation_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [exists_iterate_close_to_constant, ite_eq_left hI, invariant_pair_approximation_iff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [exists_iterate_close_to_constant, ite_eq_right hI])) (h (iterate_relation_right a b))

theorem inf_sup_reconstruction (h : Y.power_series_evaluation_condition I) : Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ exists_common_exceptional_integer I) a (exists_iterate_close_to_constant I a b) := ⟨Y.trans e (Y.symm (h (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩
  exact (Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I).trans (le_sup_left (a := Y ⊓ exists_common_exceptional_integer I) h₁) (le_sup_right (b := exists_integral_tuple_of_valuation_bound I) (iterate_relation_right a b))

theorem exceptional_subspace_union (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I') (hd : Disjoint I I') :
    Y ⊓ exists_common_exceptional_integer I ⊔ Y' ⊓ exists_common_exceptional_integer I' = Y ⊓ Y' ⊓ exists_common_exceptional_integer (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((exceptional_integer_le_of_disjoint hd).trans h')
  · exact inf_le_right.trans (exceptional_integer_mono Finset.subset_union_left)
  · exact inf_le_right.trans ((exceptional_integer_le_of_disjoint hd.symm).trans h)
  · exact inf_le_right.trans (exceptional_integer_mono Finset.subset_union_right)
  have h₁ : (Y ⊓ exists_common_exceptional_integer I) a (exists_iterate_close_to_constant I a b) := ⟨Y.trans e.1.1 (Y.symm (h (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩
  have h₂ : (Y' ⊓ exists_common_exceptional_integer I') (exists_iterate_close_to_constant I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (exceptional_integer_le_of_disjoint hd (exists_common_exceptional_integer_1 a b)))) e.1.2, uniform_criterion_iff_congruent.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (uniform_criterion_iff_congruent.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ exists_common_exceptional_integer I') h₁) (le_sup_right (a := Y ⊓ exists_common_exceptional_integer I) h₂)

def relation_supported_on (I : Finset N) (Z : RelationTerm N) : Prop := ∀ c a b, Z a b → Z (exists_iterate_close_to_constant I c a) (exists_iterate_close_to_constant I c b)

theorem supported_on_inf_exceptional (h : Y.power_series_evaluation_condition I) : relation_supported_on I (Y ⊓ exists_common_exceptional_integer I) := fun c a b e =>
  ⟨Y.trans (h (iterate_relation_right c a)) (Y.trans e.1 (Y.symm (h (iterate_relation_right c b)))),
    (exists_common_exceptional_integer I).trans ((exists_common_exceptional_integer I).symm (exists_common_exceptional_integer_1 c a)) (exists_common_exceptional_integer_1 c b)⟩

theorem relation_supported_on.intertwining_of_right_inverse (h : relation_supported_on I Z) (h' : relation_supported_on I' Z) : relation_supported_on (I ∩ I') Z := fun c a b e => by
  simpa only [coordinate_update_inter] using h' c _ _ (h c a b e)

theorem relation_supported_on.supported_eq_sup_inf (h : relation_supported_on I Z) (le : Z ≤ exists_common_exceptional_integer I) : Z = (Z ⊔ exists_integral_tuple_of_valuation_bound I) ⊓ exists_common_exceptional_integer I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ exists_integral_tuple_of_valuation_bound I ≤ Setoid.comap (exists_iterate_close_to_constant I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (exists_iterate_close_to_constant I a u) (exists_iterate_close_to_constant I a v)
      rw [residue_iterate_congr a huv]
  have := hle e.1
  change Z (exists_iterate_close_to_constant I a a) (exists_iterate_close_to_constant I a b) at this
  rwa [iterate_eq_of_common_exception ((exists_common_exceptional_integer I).refl' a), iterate_eq_of_common_exception e.2] at this

theorem le_exceptional_inter (h : Z ≤ exists_common_exceptional_integer I) (h' : Z ≤ exists_common_exceptional_integer I') : Z ≤ exists_common_exceptional_integer (I ∩ I') := fun a b e =>
  uniform_criterion_iff_congruent.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [uniform_criterion_iff_congruent.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), uniform_criterion_iff_congruent.1 (h e) n hI]

theorem move_bot_1 (g : Equiv.Perm (local_residue_space N)) : (⊥ : RelationTerm N).move g = ⊥ := (relation_term_order_iso g).map_bot
theorem move_top_1 (g : Equiv.Perm (local_residue_space N)) : (⊤ : RelationTerm N).move g = ⊤ := (relation_term_order_iso g).map_top

theorem move_exceptional_integer_of_disjoint {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (exists_common_exceptional_integer I').move g = exists_common_exceptional_integer I' := by
  have split : exists_common_exceptional_integer I' = exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer (I ∪ I') := by
    refine le_antisymm (le_inf (exceptional_integer_le_of_disjoint hd.symm) (exceptional_integer_mono Finset.subset_union_right)) fun a b e => ?_
    refine uniform_criterion_iff_congruent.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [invariant_pair_approximation_iff.1 e.1 n hI, uniform_criterion_iff_congruent.1 e.2 n (by simp [hI, hn])]
  rw [split, RelationTerm.move_inf, hg.move_prefix_image.1, (hg.mono Finset.subset_union_left).move_prefix_image.2]

theorem renaming_conj {g r : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (h₁ : (exists_integral_tuple_of_valuation_bound I).move r = exists_integral_tuple_of_valuation_bound I')
    (h₂ : (exists_common_exceptional_integer I).move r = exists_common_exceptional_integer I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [move_iff_1, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [move_iff_1, Equiv.Perm.inv_def] using hg.2 _ _ (move_iff_1.1 e)

end Ari_102.FiniteConfigurations_3
