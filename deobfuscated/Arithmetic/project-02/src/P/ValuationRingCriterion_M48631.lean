import P.ProjectiveImageCriterion_M51939
import P.MatrixPlaceEstimate_M26172
import P.SubmoduleAbsoluteValueBound_M57118
import P.ValuationRestrictionConditionHolds_M18817
import P.PolynomialEliminationConditionHolds_M56704

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

theorem valuation_ring_criterion : ring_structure_condition := by
  intro o nhds_within_eq_of_generation_bounds k K _ _ _ _ z g n₀ n₁ N s
  have re := polynomial_elimination_condition_holds o.exists_map_of_projective_relations.has_100 o.val.relation_of_nonmembership
  have local_congruence_of_intertwining := matrix_place_estimate o.term.exists_complementary_rank_minor (submodule_absolute_value_bound o.exists_map_of_projective_relations.has_100 o.val.relation_of_nonmembership re)
    (valuation_restriction_condition_holds_6 o.exists_map_of_projective_relations.has_100 o.val o.val.absolute_value_compatibility_18 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (nhds_within_eq_of_generation_bounds.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : homogeneous_elimination_estimate n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : branch_index_type g n₀ n₁ → K | PolynomialIdentityWitness X b ∧ ∀ w : homogeneous_elimination_estimate n₀ n₁,
        Dua_100 X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, exists_eq_of_mixed_moments X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((local_congruence_of_intertwining k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (Dua_100.pow_mul_mem_of_span_mul_le h1 i) _
        (Dua_100.pow_mul_mem_of_span_mul_le (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : homogeneous_elimination_estimate n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end w_arith.EffectiveForm_1
