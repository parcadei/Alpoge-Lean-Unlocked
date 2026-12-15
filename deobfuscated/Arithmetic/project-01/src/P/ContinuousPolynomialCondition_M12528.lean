module

public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem aeval_weighted_smul_2 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem continuous_polynomial_condition_28 : continuity_bound_of_polynomial_continuity := by
  intro blo_104 g M hM first_period_eq γ hγ σ ζ hζ
  obtain ⟨h_arg_13835, h_arg_12440, h_arg_8091, -, hτ⟩ := blo_104 g M hM first_period_eq γ hγ
  refine ⟨σ.trans h_arg_13835, fun c => ζ c * h_arg_12440 (σ c),
    fun c => by rw [mul_pow, hζ, h_arg_8091, one_mul], fun τ h_mem_2368 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ h_mem_2368
  refine ⟨h, hh, fun k G hG => ?_⟩
  have com_102 : twisted_period_family σ ζ (siegel_transform γ τ) = fun i => h ^ frame_index_degree g M i *
      twisted_period_family (σ.trans h_arg_13835) (fun c => ζ c * h_arg_12440 (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [twisted_period_family, frame_index_degree, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [twisted_period_family, frame_index_degree, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [com_102, aeval_weighted_smul_2 _ hG]

end w_arith.AbelianHeights_1
