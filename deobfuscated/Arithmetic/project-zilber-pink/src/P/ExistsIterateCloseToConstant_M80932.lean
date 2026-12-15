module
public import P.EvalWeightedHomogeneousScale_M73749
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteSumIntegration_1
open coefficient_order_condition configuration_space
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' D : Finset N} {x x' : configuration_space N} {Y Y' Z : RelationTerm N}

private def exists_iterate_close_to_constant (I : Finset N) (a b : local_residue_space N) : local_residue_space N := fun n => if n ∈ I then b n else a n
private theorem iterate_relation_right (a b : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_iterate_close_to_constant I a b) b := invariant_pair_approximation_iff.2 fun n hn => by simp [exists_iterate_close_to_constant, hn]
private theorem exists_common_exceptional_integer_1 (a b : local_residue_space N) : exists_common_exceptional_integer I a (exists_iterate_close_to_constant I a b) := uniform_criterion_iff_congruent.2 fun n hn => by simp [exists_iterate_close_to_constant, hn]
private theorem local_relation_of_integral_tuple (h : Y.power_series_evaluation_condition I) {a b : local_residue_space N} (e : exists_integral_tuple_of_valuation_bound I a b) : Y a b := h e
private theorem rel_sup_eq_exp_increment {r s : RelationTerm N} {a c b : local_residue_space N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem exceptional_integer_le_of_disjoint (hd : Disjoint I D) : exists_common_exceptional_integer I ≤ exists_integral_tuple_of_valuation_bound D :=
  fun _ _ e => invariant_pair_approximation_iff.2 fun n hn => uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)

theorem exceptional_inf_eq_bot : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [invariant_pair_approximation_iff.1 e.1 n hn, uniform_criterion_iff_congruent.1 e.2 n hn]

theorem inf_sup_reconstruction (h : Y.power_series_evaluation_condition I) : Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    rel_sup_eq_exp_increment ⟨Setoid.trans' Y e (Setoid.symm' Y (local_relation_of_integral_tuple h (iterate_relation_right a b))),
        exists_common_exceptional_integer_1 a b⟩ (iterate_relation_right a b)

theorem le_of_inf_disjoint_coordinates_le (hY : Y.power_series_evaluation_condition I) (int_109 : Z.power_series_evaluation_condition I) (hd : Disjoint I D) (h : Y ⊓ exists_integral_tuple_of_valuation_bound D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ exists_integral_tuple_of_valuation_bound D) a (exists_iterate_close_to_constant I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (local_relation_of_integral_tuple hY (iterate_relation_right a b))), exceptional_integer_le_of_disjoint hd (exists_common_exceptional_integer_1 a b)⟩
  exact Setoid.trans' Z (h hc) (local_relation_of_integral_tuple int_109 (iterate_relation_right a b))

theorem configuration_eval_condition (x : configuration_space N) (I : Finset N) (t : ℝ) : (x.relative_differential_annulus_bound I t).power_series_evaluation_condition I := le_sup_right

theorem galois_weight_bound_mono (h : x.FiniteLeftContinuousFiltration I) : Monotone (x.relative_differential_annulus_bound I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem filtration_eq_of_pos (h : x.FiniteLeftContinuousFiltration I) {t : ℝ} (ht : 0 < t) : x.relative_differential_annulus_bound I t = x t := sup_eq_left.2 (h.pos t ht)

theorem annulus_bound_eq_shift (ϱ t : ℝ) : (x.lift ϱ I).relative_differential_annulus_bound I t = x.relative_differential_annulus_bound I (t - ϱ) := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.lift]
  split_ifs
  · exact inf_sup_reconstruction (configuration_eval_condition x I _)
  · exact sup_eq_left.2 (configuration_eval_condition x I _)

theorem annulus_bound_eq_piecewise (h : Y.power_series_evaluation_condition I) (t : ℝ) : (F Y).relative_differential_annulus_bound I t = if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else if t ≤ 1 then Y else ⊤ := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem step_bound_formula (t : ℝ) : (exists_bounded_local_ideal_expansion : configuration_space N).relative_differential_annulus_bound I t = if t ≤ 0 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F]
  split_ifs <;> first | linarith | simp

theorem annulus_bound_eq_ite (t : ℝ) : (F (exists_integral_tuple_of_valuation_bound I)).relative_differential_annulus_bound I t = if t ≤ 1 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.F]
  split_ifs <;> first | linarith | simp

theorem annulus_filtration_eq_threshold (t : ℝ) : (finite_family_element ⊤ I).relative_differential_annulus_bound I t = if t ≤ -1 then exists_integral_tuple_of_valuation_bound I else ⊤ := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.finite_family_element]
  split_ifs
  · simp
  · exact inf_sup_reconstruction le_top
  · simp

theorem annulus_bound_move {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).relative_differential_annulus_bound I t = (x.relative_differential_annulus_bound I t).move g := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.move]
  rw [RelationTerm.move_sup, hg.move_prefix_image.1]

theorem annulus_bound_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').relative_differential_annulus_bound (I ∪ I') t = x.relative_differential_annulus_bound I t ⊓ x'.relative_differential_annulus_bound I' t := by
  simp only [configuration_space.relative_differential_annulus_bound, configuration_space.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ exists_common_exceptional_integer I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ exists_common_exceptional_integer I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((exceptional_integer_le_of_disjoint hd).trans le_sup_right)
      · exact hx'.trans ((exceptional_integer_le_of_disjoint hd.symm).trans le_sup_right)
      · exact (finite_index_bound_antitone Finset.subset_union_left).trans le_sup_right
      · exact (finite_index_bound_antitone Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (exists_iterate_close_to_constant I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (local_relation_of_integral_tuple (configuration_eval_condition x I t) (iterate_relation_right a b))),
            exists_common_exceptional_integer_1 a b⟩
      have hcd : x' t (exists_iterate_close_to_constant I a b) (exists_iterate_close_to_constant I' (exists_iterate_close_to_constant I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, exists_common_exceptional_integer_1 _ b⟩
        have hca := Setoid.symm' _ (local_relation_of_integral_tuple (configuration_eval_condition x' I' t) (exceptional_integer_le_of_disjoint hd (exists_common_exceptional_integer_1 a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (local_relation_of_integral_tuple (configuration_eval_condition x' I' t) (iterate_relation_right _ b))))
      refine rel_sup_eq_exp_increment (rel_sup_eq_exp_increment hac hcd) (invariant_pair_approximation_iff.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [exists_iterate_close_to_constant, h1]
      · simp [exists_iterate_close_to_constant, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((finite_index_bound_antitone Finset.subset_union_left).trans (h.pos t ht'))
      ((finite_index_bound_antitone Finset.subset_union_right).trans (h'.pos t ht')))

theorem annulus_bound_intersection (h : x.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (t : ℝ) :
    x.relative_differential_annulus_bound (I ∪ D) t = x.relative_differential_annulus_bound I t ⊓ (exists_bounded_local_ideal_expansion : configuration_space N).relative_differential_annulus_bound D t := by
  have := annulus_bound_union h (Ari_102.configuration_space.empty_configuration_filtration (I := D)) hd t
  rwa [Ari_102.configuration_space.add_zero_and_zero_add] at this

theorem conditional_bound_comparable (hY : Y.power_series_evaluation_condition I) (p : Prop) [Decidable p] :
    Y ≤ (if p then exists_integral_tuple_of_valuation_bound I else ⊤) ∨ (if p then exists_integral_tuple_of_valuation_bound I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end Ari_102.FiniteSumIntegration_1
