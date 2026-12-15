module

public import P.EvalWeightedHomogeneousScale_M73749
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteSumIntegration_1
open coefficient_order_condition configuration_space
set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' D : Finset N} {x x' : configuration_space N} {Y Y' Z : RelationTerm N}

private def exists_iterate_close_to_constant (I : Finset N) (a b : local_residue_space N) : local_residue_space N := fun n => if n ∈ I then b n else a n

private theorem iterate_relation_right (a b : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_iterate_close_to_constant I a b) b := invariant_pair_approximation_iff.2 fun _ hn => ite_eq_left hn
private theorem exists_common_exceptional_integer_1 (a b : local_residue_space N) : exists_common_exceptional_integer I a (exists_iterate_close_to_constant I a b) := uniform_criterion_iff_congruent.2 fun _ hn => (ite_eq_right hn).symm

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I D) : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound D :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

theorem exceptional_inf_eq_bot : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [invariant_pair_approximation_iff.1 e.1 n hn, uniform_criterion_iff_congruent.1 e.2 n hn]

theorem inf_sup_reconstruction (h : Y.power_series_evaluation_condition I) : Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ exists_common_exceptional_integer I) a (exists_iterate_close_to_constant I a b) := ⟨Y.trans e (Y.symm (h (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩
  exact (Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I).trans (le_sup_left (a := Y ⊓ exists_common_exceptional_integer I) h₁) (le_sup_right (b := exists_integral_tuple_of_valuation_bound I) (iterate_relation_right a b))

theorem le_of_inf_disjoint_coordinates_le (hY : Y.power_series_evaluation_condition I) (int_109 : Z.power_series_evaluation_condition I) (hd : Disjoint I D) (h : Y ⊓ exists_integral_tuple_of_valuation_bound D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (iterate_relation_right a b))), exceptional_integer_le_of_disjoint hd (exists_common_exceptional_integer_1 a b)⟩) (int_109 (iterate_relation_right a b))

theorem configuration_eval_condition (x : configuration_space N) (I : Finset N) (t : ℝ) : (x.relative_differential_annulus_bound I t).power_series_evaluation_condition I := le_sup_right

theorem galois_weight_bound_mono (h : x.FiniteLeftContinuousFiltration I) : Monotone (x.relative_differential_annulus_bound I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem filtration_eq_of_pos (h : x.FiniteLeftContinuousFiltration I) {t : ℝ} (ht : 0 < t) : x.relative_differential_annulus_bound I t = x t := sup_eq_left.2 (h.pos t ht)

theorem annulus_bound_eq_shift (ϱ t : ℝ) : (x.lift ϱ I).relative_differential_annulus_bound I t = x.relative_differential_annulus_bound I (t - ϱ) := by
  rw [configuration_space.relative_differential_annulus_bound, configuration_space.lift]
  split_ifs
  exacts [inf_sup_reconstruction (configuration_eval_condition x I _), sup_eq_left.2 (configuration_eval_condition x I _)]

theorem annulus_bound_eq_piecewise (h : Y.power_series_evaluation_condition I) (t : ℝ) : (F Y).relative_differential_annulus_bound I t = if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else if t ≤ 1 then Y else ⊤ := by
  rw [configuration_space.relative_differential_annulus_bound, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem step_bound_formula (t : ℝ) : (exists_bounded_local_ideal_expansion : configuration_space N).relative_differential_annulus_bound I t = if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  rw [exists_bounded_local_ideal_expansion, annulus_bound_eq_piecewise le_top, ite_self]

theorem annulus_bound_eq_ite (t : ℝ) : (F (exists_integral_tuple_of_valuation_bound I)).relative_differential_annulus_bound I t = if t ≤ 1 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  rw [annulus_bound_eq_piecewise le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem annulus_filtration_eq_threshold (t : ℝ) : (finite_family_element ⊤ I).relative_differential_annulus_bound I t = if t ≤ -1 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  rw [configuration_space.relative_differential_annulus_bound, finite_family_element]
  split_ifs
  exacts [bot_sup_eq _, inf_sup_reconstruction le_top, top_sup_eq _]

theorem annulus_bound_move {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).relative_differential_annulus_bound I t = (x.relative_differential_annulus_bound I t).move g := by
  rw [configuration_space.relative_differential_annulus_bound, configuration_space.relative_differential_annulus_bound, RelationTerm.move_sup, hg.move_prefix_image.1]
  rfl

theorem annulus_bound_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').relative_differential_annulus_bound (I ∪ I') t = x.relative_differential_annulus_bound I t ⊓ x'.relative_differential_annulus_bound I' t := by
  have le : exists_integral_tuple_of_valuation_bound (I ∪ I') ≤ x.relative_differential_annulus_bound I t ⊓ x'.relative_differential_annulus_bound I' t :=
    le_inf ((finite_index_bound_antitone Finset.subset_union_left).trans (configuration_eval_condition x I t))
      ((finite_index_bound_antitone Finset.subset_union_right).trans (configuration_eval_condition x' I' t))
  rw [configuration_space.relative_differential_annulus_bound, configuration_space.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((exceptional_integer_le_of_disjoint hd).trans (configuration_eval_condition x' I' t))
    · exact inf_le_right.trans ((exceptional_integer_le_of_disjoint hd.symm).trans (configuration_eval_condition x I t))
    ·
      have h₁ : (x.relative_differential_annulus_bound I t ⊓ exists_common_exceptional_integer I) a (exists_iterate_close_to_constant I a b) :=
        ⟨(x.relative_differential_annulus_bound I t).trans e.1 ((x.relative_differential_annulus_bound I t).symm (configuration_eval_condition x I t (iterate_relation_right a b))), exists_common_exceptional_integer_1 a b⟩
      have h₂ : (x'.relative_differential_annulus_bound I' t ⊓ exists_common_exceptional_integer I') (exists_iterate_close_to_constant I a b) (exists_iterate_close_to_constant I' (exists_iterate_close_to_constant I a b) b) :=
        ⟨(x'.relative_differential_annulus_bound I' t).trans ((x'.relative_differential_annulus_bound I' t).symm (configuration_eval_condition x' I' t (exceptional_integer_le_of_disjoint hd (exists_common_exceptional_integer_1 a b))))
          ((x'.relative_differential_annulus_bound I' t).trans e.2 ((x'.relative_differential_annulus_bound I' t).symm (configuration_eval_condition x' I' t (iterate_relation_right _ b)))), exists_common_exceptional_integer_1 _ b⟩
      have h₃ : exists_integral_tuple_of_valuation_bound (I ∪ I') (exists_iterate_close_to_constant I' (exists_iterate_close_to_constant I a b) b) b := invariant_pair_approximation_iff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [exists_iterate_close_to_constant, hn]
      exact Setoid.trans' _ (le_sup_left (b := exists_integral_tuple_of_valuation_bound (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.relative_differential_annulus_bound I' t ⊓ exists_common_exceptional_integer I') h₁) (le_sup_right (a := x.relative_differential_annulus_bound I t ⊓ exists_common_exceptional_integer I) h₂)))
        (le_sup_right (b := exists_integral_tuple_of_valuation_bound (I ∪ I')) h₃)
  · rw [← filtration_eq_of_pos h (not_le.1 ht), ← filtration_eq_of_pos h' (not_le.1 ht), sup_eq_left.2 le]

theorem annulus_bound_intersection (h : x.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (t : ℝ) :
    x.relative_differential_annulus_bound (I ∪ D) t = x.relative_differential_annulus_bound I t ⊓ (exists_bounded_local_ideal_expansion : configuration_space N).relative_differential_annulus_bound D t := by
  rw [← annulus_bound_union h configuration_space.empty_configuration_filtration hd, add_zero_and_zero_add]

theorem conditional_bound_comparable (hY : Y.power_series_evaluation_condition I) (p : Prop) [Decidable p] :
    Y ≤ (if p then exists_integral_tuple_of_valuation_bound I else ⊤) ∨ (if p then exists_integral_tuple_of_valuation_bound I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end Ari_102.FiniteSumIntegration_1
