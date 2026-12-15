import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace rational_ultrascale

theorem aeval_smul_of_homogeneous_3 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

end rational_ultrascale

theorem rational_ultrascale : RationalUltrascale := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, h_mem_1209, hr, wed_100⟩ => ?_⟩
  · rw [rational_ultrascale.aeval_smul_of_homogeneous_3 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [rational_ultrascale.aeval_smul_of_homogeneous_3 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) h_mem_1209
    · rw [rational_ultrascale.aeval_smul_of_homogeneous_3 G e hG, rational_ultrascale.aeval_smul_of_homogeneous_3 H e hH, wed_100,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end w_arith.uniform_bombieri_lang
