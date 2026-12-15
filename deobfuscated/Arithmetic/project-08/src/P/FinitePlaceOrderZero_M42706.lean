module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real

private lemma finite_place_order_zero_1 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    finite_place_order v (0 : F) = 0 := by
  simp [finite_place_order]

private lemma finite_log_sum_le_height {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem finite_place_condition_implication (h : dedekind_ideal_condition_43) : dedekind_ideal_factorization_condition := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [finite_place_order_zero_1, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(finite_place_order v x : ℝ)) * log_residue_norm v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := finite_log_sum_le_height x

end w_arith.IntegralWeierstrassModels_2
