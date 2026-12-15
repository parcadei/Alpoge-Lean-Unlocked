import P.DedekindExtensionProperty_M99131

namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6

open NumberField Module Polynomial IsDedekindDomain

private lemma finite_place_le_one_iff_valuation_le_one_1 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem integral_coordinate_condition_3 : finite_place_trace_le_one_of_monic_relation := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have int_109 : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have h_mem_1140 : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (finite_place_le_one_iff_valuation_le_one_1 w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (int_109 (he k j)).mul (h_mem_1140 k j)
  have h_loc_13692 : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have h_monic_17 : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, h_monic_17, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have trace_bound_of_entry_bounds := Algebra.isIntegral_trace (L := F) ((int_109 hω).mul h_loc_13692)
  exact (finite_place_le_one_iff_valuation_le_one_1 w _).2 (hO.isIntegral_iff_v_le_one.1 trace_bound_of_entry_bounds)

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
