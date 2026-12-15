module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exponential_condition_mono {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {c₁ c c' : ℕ} (h : galois_uniform_bound L w c₁ c) (hc : c ≤ c') :
    galois_uniform_bound L w c₁ c' := by
  intro β sc g hW a q tan_101 hst hon harnack_imaginary_part hq h_loc_17165
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_cont_42 : w.finite_ball_scale_bound c sc g sc.T := com_125.Field.Quantitative_1.FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.exists_computable_growth_exponent P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g h_cont_42 a q hst hon harnack_imaginary_part hq' h_loc_17165
  have hme_102 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.preserved_under_nonneg_shift, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hme_102,
    hy.ht.trans (mul_le_mul_of_nonneg_left hme_102 (by linarith))⟩, hd⟩

end ExtendedRiemannHypothesis_1.GaloisIntegers
