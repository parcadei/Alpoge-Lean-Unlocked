module

public import P.FlatConditionTranspose_M42797
import P.ExistsAdditiveLpIsometry_M03889
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamily

variable {I : Finset indexed_three_by_three_matrix} {j : ℕ} {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)}

theorem uniform_witnesses_move (x : configuration_space indexed_three_by_three_matrix) : exists_uniform_witnesses (x.move g) = exists_uniform_witnesses x := by
  have h : configuration_level_condition (x.move g) = configuration_level_condition x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (coefficient_order_condition.relation_term_order_iso g).injective.eq_iff)
  rw [exists_uniform_witnesses, exists_uniform_witnesses, h]

private theorem image_card_eq_of_matching_fibers {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : CMFieldProperties_1 I j ≃ CMFieldProperties_1 I j}
  (he : ∀ (Y : RelationTerm indexed_three_by_three_matrix) ω ω', (e ω).scaled_pair_sum (Y.move g) = (e ω').scaled_pair_sum (Y.move g) ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y)
include he

theorem relation_term_bound_move (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound (Y.move g) I j = relation_term_bound Y I j := by
  rw [relation_term_bound, relation_term_bound, ← image_card_eq_of_matching_fibers (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem configuration_statistic_move (x : configuration_space indexed_three_by_three_matrix) : configuration_statistic (x.move g) I j = configuration_statistic x I j := by
  simp only [configuration_statistic, configuration_space.move, relation_term_bound_move he]

theorem valuation_transfer_move_equiv (x : configuration_space indexed_three_by_three_matrix) : ((configuration_valuation_transfer I j (x.move g)).exi_108 e).Eqv (configuration_valuation_transfer I j x) := by
  have hw : ((configuration_transfer I j (x.move g) (exists_uniform_witnesses x)).exi_108 e).wei_121 = (configuration_transfer I j x (exists_uniform_witnesses x)).wei_121 :=
    congrArg Neg.neg (configuration_statistic_move he x)
  rw [configuration_valuation_transfer, configuration_valuation_transfer, uniform_witnesses_move]
  refine ⟨PeriodMatrix.weight_condition_of_fiber_comparison ((PeriodMatrix.configuration_weightless_point_mass ..).exi_108 e) (PeriodMatrix.configuration_weightless_point_mass ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    PeriodMatrix.weight_condition_of_fiber_comparison (PeriodMatrix.configuration_weightless_point_mass ..) ((PeriodMatrix.configuration_weightless_point_mass ..).exi_108 e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end Ari_102.FiniteConfigurations.FiniteMatrixFamily
