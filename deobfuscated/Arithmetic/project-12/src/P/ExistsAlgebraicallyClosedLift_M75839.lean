module

public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteCounting_2
open coefficient_order_condition
set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (local_residue_space N)}

abbrev finite_index_space_1 (I : Finset N) : Type := (n : I) → Fin (SizedAtLeastTwo.size (n : N))

def exists_algebraically_closed_lift (I : Finset N) (ω : local_residue_space N) : finite_index_space_1 I := fun n => ω n

def weighted_fiber_estimate_of_bounds (I : Finset N) (ω : local_residue_space N) (a : finite_index_space_1 I) : local_residue_space N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem comparison_iff_lift_eq {ω ω' : local_residue_space N} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ exists_algebraically_closed_lift I ω = exists_algebraically_closed_lift I ω' := Iff.rfl

theorem lift_coordinate_section (ω : local_residue_space N) (a : finite_index_space_1 I) : exists_algebraically_closed_lift I (weighted_fiber_estimate_of_bounds I ω a) = a :=
  funext fun n => by simp [exists_algebraically_closed_lift, weighted_fiber_estimate_of_bounds]

theorem exceptional_integer_after_update (ω : local_residue_space N) (a : finite_index_space_1 I) : exists_common_exceptional_integer I (weighted_fiber_estimate_of_bounds I ω a) ω :=
  uniform_criterion_iff_congruent.2 fun n hn => by simp [weighted_fiber_estimate_of_bounds, hn]

theorem extension_restrict_eq (a : finite_index_space_1 I) : exists_algebraically_closed_lift I (exists_countable_compatible_extension I a) = a :=
  funext fun n => by simp [exists_algebraically_closed_lift, exists_countable_compatible_extension]

theorem extensions_compatible (a b : finite_index_space_1 I) : exists_common_exceptional_integer I (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) :=
  uniform_criterion_iff_congruent.2 fun n hn => by simp [exists_countable_compatible_extension, hn]

theorem valuation_bound_of_lift (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I (exists_algebraically_closed_lift I ω)) ω :=
  comparison_iff_lift_eq.2 (extension_restrict_eq _)

theorem eq_of_residue_agreement {ω ω' : local_residue_space N} (h : exists_integral_tuple_of_valuation_bound I ω ω') (h' : exists_common_exceptional_integer I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [invariant_pair_approximation_iff.1 h n hn, uniform_criterion_iff_congruent.1 h' n hn]

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I I') : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound I' :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

def map_derivation_eq_derivation_map (I : Finset N) (g : Equiv.Perm (local_residue_space N)) (a : finite_index_space_1 I) : finite_index_space_1 I :=
  exists_algebraically_closed_lift I (g (exists_countable_compatible_extension I a))

theorem root_weight_apply (hg : Renaming g I) (ω : local_residue_space N) : exists_algebraically_closed_lift I (g ω) = map_derivation_eq_derivation_map I g (exists_algebraically_closed_lift I ω) :=
  (hg.2 _ _ (valuation_bound_of_lift ω)).symm

theorem renaming_map_injective (hg : Renaming g I) : Function.Injective (map_derivation_eq_derivation_map I g) := by
  intro a b e
  have hoff : exists_common_exceptional_integer I (g (exists_countable_compatible_extension I a)) (g (exists_countable_compatible_extension I b)) :=
    (exists_common_exceptional_integer I).trans (hg.1 _) ((exists_common_exceptional_integer I).trans (extensions_compatible a b) ((exists_common_exceptional_integer I).symm (hg.1 _)))
  have := g.injective (eq_of_residue_agreement (comparison_iff_lift_eq.2 e) hoff)
  rw [← extension_restrict_eq a, this, extension_restrict_eq]

theorem renaming_ext {g' : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : map_derivation_eq_derivation_map I g = map_derivation_eq_derivation_map I g') : g = g' := by
  ext1 ω
  refine eq_of_residue_agreement (comparison_iff_lift_eq.2 ?_) ((exists_common_exceptional_integer I).trans (hg.1 ω) ((exists_common_exceptional_integer I).symm (hg'.1 ω)))
  rw [root_weight_apply hg, root_weight_apply hg', e]

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => renaming_map_injective hg ?_⟩
  · simpa using (exists_common_exceptional_integer I).symm (hg.1 (g.symm ω))
  · change map_derivation_eq_derivation_map I g (exists_algebraically_closed_lift I _) = map_derivation_eq_derivation_map I g (exists_algebraically_closed_lift I _)
    rw [← root_weight_apply hg, ← root_weight_apply hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def renaming_perm (hg : Renaming g I) : Equiv.Perm (finite_index_space_1 I) :=
  Equiv.ofBijective (map_derivation_eq_derivation_map I g) (renaming_map_injective hg).bijective_of_finite

theorem extension_compatible_with_renaming (hg : Renaming g I) (a : finite_index_space_1 I) :
    exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I (renaming_perm hg a)) (g (exists_countable_compatible_extension I a)) := valuation_bound_of_lift _

theorem lift_update_inverse (e : Equiv.Perm (finite_index_space_1 I)) (ω : local_residue_space N) :
    weighted_fiber_estimate_of_bounds I (weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))) (e.symm (exists_algebraically_closed_lift I (weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))))) = ω := by
  refine eq_of_residue_agreement (I := I) (comparison_iff_lift_eq.2 ?_) ((exists_common_exceptional_integer I).trans (exceptional_integer_after_update _ _) (exceptional_integer_after_update _ _))
  rw [lift_coordinate_section, lift_coordinate_section, e.symm_apply_apply]

def extend_finite_permutation (I : Finset N) (e : Equiv.Perm (finite_index_space_1 I)) : Equiv.Perm (local_residue_space N) where
  toFun ω := weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))
  invFun ω := weighted_fiber_estimate_of_bounds I ω (e.symm (exists_algebraically_closed_lift I ω))
  left_inv := lift_update_inverse e
  right_inv := lift_update_inverse e.symm

theorem algebraic_lift_equivariant (e : Equiv.Perm (finite_index_space_1 I)) (ω : local_residue_space N) :
    exists_algebraically_closed_lift I (extend_finite_permutation I e ω) = e (exists_algebraically_closed_lift I ω) := lift_coordinate_section _ _

theorem permutation_is_renaming (e : Equiv.Perm (finite_index_space_1 I)) : Renaming (extend_finite_permutation I e) I := by
  refine ⟨fun ω => exceptional_integer_after_update _ _, fun ω ω' h => comparison_iff_lift_eq.2 ?_⟩
  rw [algebraic_lift_equivariant, algebraic_lift_equivariant, comparison_iff_lift_eq.1 h]

theorem relation_congr {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) {a a' b b' : local_residue_space N} (ha : exists_integral_tuple_of_valuation_bound I a a') (hb : exists_integral_tuple_of_valuation_bound I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem move_preserves_residue_bound (hg : Renaming g I) {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I (Y.move g) = exists_uniform_residue_bound I Y := by
  classical
  have hg' := renaming_symm hg
  unfold exists_uniform_residue_bound
  refine Fintype.expect_equiv (renaming_perm hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (renaming_perm hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (relation_congr hY (extension_compatible_with_renaming hg' a) (extension_compatible_with_renaming hg' b)).symm

theorem exists_perm_of_card_fibers_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end Ari_102.FiniteCounting_2
