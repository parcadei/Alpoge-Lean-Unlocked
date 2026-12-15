module
public import P.StandardMonomialFamily_M01572

noncomputable section
namespace Corollaries_1.Curves_1

open MvPolynomial w_arith.V

private lemma projective_functional_homogeneous {F L A : Type} [Field F] [Field L] (z : FieldValuedPoint L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (projective_functional z H).IsHomogeneous n := by
  unfold projective_functional
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma aeval_translate_zero {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem number_field_absolute_value_bound_39 : absolute_value_growth_of_absolute_height := by
  classical
  intro hT G h_loc_4955 F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz h_loc_8654
  set D₁ := G (g + D₀)
  have exists_weighted_homogeneous_monic_relation : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (projective_functional z (standard_monomial_polynomial_1 P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le h_loc_8654 hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := projective_functional_homogeneous z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact exists_weighted_homogeneous_monic_relation e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact aeval_translate_zero R
  · intro v wed_100
    have h0 : v = 0 := by
      refine h_loc_4955 F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := wed_100 _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end Corollaries_1.Curves_1
