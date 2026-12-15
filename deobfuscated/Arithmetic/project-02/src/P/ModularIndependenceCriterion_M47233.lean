import P.AdmissibleSubobjectAction_M14858

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_criterion_1 : modular_independence_transfer := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have weighted_product_pos_and_bound : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v wed_100 => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v wed_100, ih _ (h.map v wed_100)]
  have r1 : PeriodicSubmodule e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v wed_100 => ⟨h.map v wed_100.1,
    (hf v wed_100.1).trans ((congrArg T' wed_100.2).trans (map_zero _))⟩, fun v wed_100 => h.pow v wed_100.1⟩
  have r2 : PeriodicSubmodule e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, wed_100, rfl⟩; exact ⟨_, h.map v wed_100, hf v wed_100⟩, by rintro _ ⟨v, wed_100, rfl⟩; rw [exists_uniform_valuation_bound_of_is_algebraic e v wed_100, h.pow v wed_100]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := encard_ge_of_short_vector ζ T W)
    (g := fun j => encard_ge_of_short_vector ζ T (W ⊓ LinearMap.ker f) j + encard_ge_of_short_vector ζ T' (W.map f) j) fun j _ => by
      rw [encard_ge_of_short_vector, weighted_product_pos_and_bound _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, wed_100, rfl⟩
      exact ⟨⟨v, wed_100.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v wed_100.1, End.mem_eigenspace_iff.1 wed_100.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, weighted_product_pos_and_bound W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold encard_ge_of_short_vector at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
