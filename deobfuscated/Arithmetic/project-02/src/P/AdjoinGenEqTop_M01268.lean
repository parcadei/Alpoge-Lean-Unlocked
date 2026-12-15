import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

open IntermediateField

private theorem adjoin_gen_eq_top_1 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def derivation_of_vanishes_on_base_1 {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem adjoin_valuation_criterion : intermediate_valuation_condition_57 := by
  intro h_loc_10562 hAlg h_loc_8922 k F _ _ _ hC x hx
  obtain ⟨trace_bound_of_entry_bounds, hfin⟩ := h_loc_10562 k F x hx
  have := hC.field_identity_eq
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have h_loc_1143 : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp trace_bound_of_entry_bounds
  obtain ⟨A₀, h_arg_8512, h_arg_1673⟩ := h_loc_8922 k (adjoin k {x}) (AdjoinSimple.gen k x) h_loc_1143
    (adjoin_gen_eq_top_1 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have h_loc_2316 : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [h_arg_8512, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨derivation_of_vanishes_on_base_1 A h_loc_2316, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [h_arg_1673, map_one] at h
  exact h

end w_arith.IntermediateFieldIndependence_2
