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
  have hi : Function.Injective (RelationTerm.move g) := (coefficient_order_condition.relation_term_order_iso g).injective
  have h : configuration_level_condition (x.move g) = configuration_level_condition x := funext fun E => by
    simp only [configuration_level_condition, configuration_space.move, hi.eq_iff]
  unfold exists_uniform_witnesses; rw [h]

private theorem image_card_eq_of_matching_fibers {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : CMFieldProperties_1 I j ≃ CMFieldProperties_1 I j}
  (he : ∀ (Y : RelationTerm indexed_three_by_three_matrix) ω ω', (e ω).scaled_pair_sum (Y.move g) = (e ω').scaled_pair_sum (Y.move g) ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y)
include he

theorem relation_term_bound_move (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound (Y.move g) I j = relation_term_bound Y I j := by
  have h : univ.image (CMFieldProperties_1.scaled_pair_sum (Y.move g) ∘ e) = univ.image (CMFieldProperties_1.scaled_pair_sum (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [relation_term_bound, relation_term_bound, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (image_card_eq_of_matching_fibers (he Y))

theorem valuation_transfer_move_equiv (x : configuration_space indexed_three_by_three_matrix) : ((configuration_valuation_transfer I j (x.move g)).exi_108 e).Eqv (configuration_valuation_transfer I j x) := by
  have hw : configuration_statistic (x.move g) I j = configuration_statistic x I j := by simp only [configuration_statistic, configuration_space.move, relation_term_bound_move he]
  have hb := uniform_witnesses_move (g := g) x
  have d₁ := (PeriodMatrix.configuration_weightless_point_mass I j (x.move g) (exists_uniform_witnesses (x.move g))).exi_108 e
  have d₂ := PeriodMatrix.configuration_weightless_point_mass I j x (exists_uniform_witnesses x)
  refine ⟨PeriodMatrix.weight_condition_of_fiber_comparison d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    PeriodMatrix.weight_condition_of_fiber_comparison d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end Ari_102.FiniteConfigurations.FiniteMatrixFamily
