import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem field_condition_3 : field_relation_condition_3 := by
  intro _ h_loc_3615 h_loc_12608 h_ne_zero_828 h_loc_22298 M Γ Γ'
  by_contra eva_108
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := h_ne_zero_828 M Γ t ht
  obtain ⟨Z'⟩ := h_ne_zero_828 M Γ' t ht
  have h1 := (h_loc_22298 M Γ t Z ht).1
  have h2 := (h_loc_22298 M Γ' t Z' ht).1
  let h_loc_24876 : (Z.S ⊕ Z'.S) → DifferentialMatrixModel M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let ApproximateQuadraticForm : ∀ i, ValuationSubring (h_loc_24876 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (h_loc_24876 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let aeval_mem_span_of_quotient_span : ∀ i, (h_loc_24876 i).V := fun i =>
    Sum.rec (motive := fun i => (h_loc_24876 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have h_loc_18476 : ∀ i, CompatibleValuedDerivations (h_loc_24876 i) (ApproximateQuadraticForm i) (Af i) ∧ IntegralMonicRelation t (Af i) (aeval_mem_span_of_quotient_span i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((h_loc_3615 M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) eva_108
    · exact absurd ((h_loc_3615 M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm eva_108
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := h_loc_12608 M (Z.S ⊕ Z'.S) h_loc_24876 ApproximateQuadraticForm Af t (fun i => (h_loc_18476 i).1) hinj ht aeval_mem_span_of_quotient_span
    (fun i => (h_loc_18476 i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, finrank_quotient_eq_index M.extended_coordinate_values (ApproximateQuadraticForm (Sum.inl q)) ((h_loc_24876 (Sum.inl q)).ρ (aeval_mem_span_of_quotient_span (Sum.inl q))))
      = ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, finrank_quotient_eq_index M.extended_coordinate_values (ApproximateQuadraticForm (Sum.inr q)) ((h_loc_24876 (Sum.inr q)).ρ (aeval_mem_span_of_quotient_span (Sum.inr q))))
      = ∑ Q ∈ Z'.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => finrank_quotient_eq_index M.extended_coordinate_values Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end w_arith.SmoothCurve_1
