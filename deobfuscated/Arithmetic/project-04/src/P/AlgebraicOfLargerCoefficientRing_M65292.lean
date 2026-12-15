import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.IntermediateFieldMembership

theorem algebraic_of_larger_coefficient_ring {F K : Type} [Field F] [Field K] [Algebra F K]
    (E : IntermediateField F K) (y : K)
    (h : ∀ O : ValuationSubring K, (∀ e ∈ E, e ∈ O) → y ∈ O) : IsAlgebraic E y := by
  have hy :
      y ∈ (⨅ V : {V : ValuationSubring K // (E : Set K) ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => h V.1 fun e he => V.2 he
  rw [iInf_valuationSubring_superset] at hy
  obtain ⟨q, hq, h_loc_14388⟩ := hy
  let φ : Subring.closure (E : Set K) →+* E :=
    { toFun := fun a => ⟨a, (Subring.closure_le (t := E.toSubfield.toSubring)).mpr le_rfl a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine IsIntegral.isAlgebraic ⟨q.map φ, hq.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  exact h_loc_14388

end w_arith.dyadic_derivation_condition.IntermediateFieldMembership
