import P.ExistsHomogeneousRatio_M09355
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem transcendence_of_valuation_pair {O R : IntermediateField κ Ω} (lt : O < R) (vanishing_of_monomial_relations : ∀ a ∈ R, IsAlgebraic O a → a ∈ O)
    (exists_rational_intertwiner_of_weight_vanishing : ∀ a : Fin 3 → Ω, (∀ i, a i ∈ R) → ¬ AlgebraicIndependent κ a) {u w : Ω} (hu : u ∈ O) (hw : w ∈ O)
    (local_condition_of_not_dvd : Transcendental κ u) : IsAlgebraic κ⟮u⟯ w := by
  by_contra t1
  refine lt.not_ge fun a ha => vanishing_of_monomial_relations a ha (by_contra fun t2 => ?_)
  have ist_101 : AlgebraicIndependent κ fun o : Option Unit => o.elim w fun _ => u :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 local_condition_of_not_dvd,
      fun h => t1 (IntermediateField.isAlgebraic_adjoin_iff.2 (by rwa [Set.range_const] at h))⟩
  have le : Algebra.adjoin κ (Set.range fun o : Option Unit => o.elim w fun _ => u) ≤ O.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨_ | _, rfl⟩; exacts [hw, hu])
  have ite_101 := (AlgebraicIndependent.option_iff (a := a)).2 ⟨ist_101, fun h => t2 (h.tower_top_of_subalgebra_le le)⟩
  refine exists_rational_intertwiner_of_weight_vanishing _ (fun i => ?_) (ite_101.comp ![none, some none, some (some ())] (by decide))
  fin_cases i
  exacts [ha, lt.le hw, lt.le hu]
theorem section_value_spec_map_comp {L : Type} [Field L] [Algebra κ L] (g : L →ₐ[κ] Ω) {u w : L} (h : IsAlgebraic κ⟮u⟯ w) : IsAlgebraic κ⟮g u⟯ (g w) := by
  have le : κ⟮u⟯ ≤ κ⟮g u⟯.comap g := adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ (g u))
  exact h.ringHom_of_comp_eq ((g.toRingHom.comp (algebraMap κ⟮u⟯ L)).codRestrict κ⟮g u⟯ fun b => le b.2) g.toRingHom
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

end AlgebraicCoordinates_1.admissible_local_sections
