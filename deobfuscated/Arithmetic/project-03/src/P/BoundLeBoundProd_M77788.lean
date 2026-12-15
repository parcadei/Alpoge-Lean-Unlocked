module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

private theorem bound_le_bound_prod (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem regular_family_divisor_bound (hL : AbsoluteValueExtensionLaws) (hW : local_valuation_condition_1) {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k}
    {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (D : V.CartierDivisor) (l : V.local_model) (f : Fin (q + 1) → V.K)
    (hl : D.divisor_place_condition l) (hf : ∀ i, D.regular_on_affine (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.log_has_finite_support_of_finite_ne_one → (∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value_1 (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.exists_derivation_test_family i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (bound_le_bound_prod hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
