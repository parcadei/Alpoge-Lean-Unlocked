module
public import P.AbsoluteValueExtensionLaws_M72557
import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
  w_arith.V.SchemeSetting_1 ProperIntegralVariety

variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

omit [NumberField k] in
theorem regular_nonzero_of_nonempty {D : V.CartierDivisor} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem valuation_of_tuple_coordinate {A : V.CartierDivisor} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.divisor_coordinate_condition m σ) (𝒜 : V.PolynomialReconstructionConditions q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.regular_on_affine (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : rationals_and_tuple_mem_valuation_subring O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.mem_of_mem_adjoin (((𝒜.exists_derivation_test_family i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.cartier_eqn_ne_zero x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing_1 x).mul_mem (hA.2.2.1 l x) ((localRing_1 x).pow_mem (ha x hx).2.1 m)

theorem algebraic_independent_coordinate_ratios_1 {A : V.CartierDivisor} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.divisor_coordinate_condition m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
