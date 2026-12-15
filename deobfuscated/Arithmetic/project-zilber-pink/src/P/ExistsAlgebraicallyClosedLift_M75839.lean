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
  funext fun n => dite_eq_left n.2

theorem exceptional_integer_after_update (ω : local_residue_space N) (a : finite_index_space_1 I) : exists_common_exceptional_integer I (weighted_fiber_estimate_of_bounds I ω a) ω :=
  uniform_criterion_iff_congruent.2 fun _ hn => dite_eq_right hn

theorem extension_restrict_eq (a : finite_index_space_1 I) : exists_algebraically_closed_lift I (exists_countable_compatible_extension I a) = a :=
  funext fun n => dite_eq_left n.2

theorem extensions_compatible (a b : finite_index_space_1 I) : exists_common_exceptional_integer I (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) :=
  uniform_criterion_iff_congruent.2 fun _ hn => by simp [exists_countable_compatible_extension, hn]

theorem valuation_bound_of_lift (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I (exists_algebraically_closed_lift I ω)) ω :=
  invariant_pair_approximation_iff.2 fun _ hn => dite_eq_left hn

theorem eq_of_residue_agreement {ω ω' : local_residue_space N} (h : exists_integral_tuple_of_valuation_bound I ω ω') (h' : exists_common_exceptional_integer I ω ω') : ω = ω' :=
  funext fun n => if hn : n ∈ I then invariant_pair_approximation_iff.1 h n hn else uniform_criterion_iff_congruent.1 h' n hn

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I I') : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound I' :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

def map_derivation_eq_derivation_map (I : Finset N) (g : Equiv.Perm (local_residue_space N)) (a : finite_index_space_1 I) : finite_index_space_1 I :=
  exists_algebraically_closed_lift I (g (exists_countable_compatible_extension I a))

theorem root_weight_apply (hg : Renaming g I) (ω : local_residue_space N) : exists_algebraically_closed_lift I (g ω) = map_derivation_eq_derivation_map I g (exists_algebraically_closed_lift I ω) :=
  comparison_iff_lift_eq.1 (hg.2 _ _ ((exists_integral_tuple_of_valuation_bound I).symm (valuation_bound_of_lift ω)))

theorem renaming_map_injective (hg : Renaming g I) : Function.Injective (map_derivation_eq_derivation_map I g) := by
  intro a b e
  have hoff : exists_common_exceptional_integer I (g (exists_countable_compatible_extension I a)) (g (exists_countable_compatible_extension I b)) :=
    (exists_common_exceptional_integer I).trans (hg.1 _) ((exists_common_exceptional_integer I).trans (extensions_compatible a b) ((exists_common_exceptional_integer I).symm (hg.1 _)))
  have := g.injective (eq_of_residue_agreement (comparison_iff_lift_eq.2 e) hoff)
  rw [← extension_restrict_eq a, ← extension_restrict_eq b, this]

theorem renaming_ext {g' : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : map_derivation_eq_derivation_map I g = map_derivation_eq_derivation_map I g') : g = g' :=
  Equiv.ext fun ω => eq_of_residue_agreement
    (comparison_iff_lift_eq.2 (by rw [root_weight_apply hg, root_weight_apply hg', e]))
    ((exists_common_exceptional_integer I).trans (hg.1 ω) ((exists_common_exceptional_integer I).symm (hg'.1 ω)))

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => (exists_common_exceptional_integer I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e => ?_⟩
  refine comparison_iff_lift_eq.2 (renaming_map_injective hg ?_)
  rw [← root_weight_apply hg, ← root_weight_apply hg, g.apply_symm_apply, g.apply_symm_apply]
  exact comparison_iff_lift_eq.1 e

def renaming_perm (hg : Renaming g I) : Equiv.Perm (finite_index_space_1 I) :=
  Equiv.ofBijective (map_derivation_eq_derivation_map I g) (renaming_map_injective hg).bijective_of_finite

theorem extension_compatible_with_renaming (hg : Renaming g I) (a : finite_index_space_1 I) :
    exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I (renaming_perm hg a)) (g (exists_countable_compatible_extension I a)) :=
  comparison_iff_lift_eq.2 (extension_restrict_eq _)

theorem lift_update_inverse (e : Equiv.Perm (finite_index_space_1 I)) (ω : local_residue_space N) :
    weighted_fiber_estimate_of_bounds I (weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))) (e.symm (exists_algebraically_closed_lift I (weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))))) = ω := by
  rw [lift_coordinate_section, Equiv.symm_apply_apply]
  funext n
  simp only [weighted_fiber_estimate_of_bounds, exists_algebraically_closed_lift]
  split_ifs <;> rfl

def extend_finite_permutation (I : Finset N) (e : Equiv.Perm (finite_index_space_1 I)) : Equiv.Perm (local_residue_space N) where
  toFun ω := weighted_fiber_estimate_of_bounds I ω (e (exists_algebraically_closed_lift I ω))
  invFun ω := weighted_fiber_estimate_of_bounds I ω (e.symm (exists_algebraically_closed_lift I ω))
  left_inv := lift_update_inverse e
  right_inv := lift_update_inverse e.symm

theorem algebraic_lift_equivariant (e : Equiv.Perm (finite_index_space_1 I)) (ω : local_residue_space N) :
    exists_algebraically_closed_lift I (extend_finite_permutation I e ω) = e (exists_algebraically_closed_lift I ω) :=
  lift_coordinate_section ω _

theorem permutation_is_renaming (e : Equiv.Perm (finite_index_space_1 I)) : Renaming (extend_finite_permutation I e) I :=
  ⟨fun ω => exceptional_integer_after_update ω _, fun ω ω' h => comparison_iff_lift_eq.2 (by
    rw [algebraic_lift_equivariant, algebraic_lift_equivariant, comparison_iff_lift_eq.1 h])⟩

theorem relation_congr {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) {a a' b b' : local_residue_space N} (ha : exists_integral_tuple_of_valuation_bound I a a') (hb : exists_integral_tuple_of_valuation_bound I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h => Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h => Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

theorem move_preserves_residue_bound (hg : Renaming g I) {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I (Y.move g) = exists_uniform_residue_bound I Y := by
  set σ := renaming_perm (renaming_symm hg)
  have key : ∀ a b, Y.move g (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) ↔ Y (exists_countable_compatible_extension I (σ a)) (exists_countable_compatible_extension I (σ b)) :=
    fun a b => relation_congr hY ((exists_integral_tuple_of_valuation_bound I).symm (extension_compatible_with_renaming _ a))
      ((exists_integral_tuple_of_valuation_bound I).symm (extension_compatible_with_renaming _ b))
  refine Fintype.expect_equiv σ _ _ fun a => ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b => ?_)
  simpa using key a b

theorem exists_perm_of_card_fibers_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b => ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end Ari_102.FiniteCounting_2
