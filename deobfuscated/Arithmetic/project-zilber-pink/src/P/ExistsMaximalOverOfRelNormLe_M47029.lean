import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem exists_maximal_over_of_rel_norm_le (J : Ideal (𝓞 M)) (blo_104 : J ≠ ⊥) (q : Ideal (𝓞 K)) (hq : q.IsPrime)
    (h : Ideal.relNorm (𝓞 K) J ≤ q) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ J ≤ Q ∧ Q.under (𝓞 K) = q := by
  have := hq
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl blo_104
  | h₂ x hx =>
    exfalso
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top] at h
    exact hq.ne_top (top_le_iff.mp h)
  | h₃ a P ha hP ih =>
    rw [map_mul] at h
    rcases hq.mul_le.mp h with h1 | h2
    · have hPb : P ≠ ⊥ := hP.ne_zero
      have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hPb).mp hP
      have h_loc_542 : P.IsMaximal := hPp.isMaximal hPb
      have : P.IsMaximal := h_loc_542
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      have : P.LiesOver (P.under (𝓞 K)) := inferInstance
      obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under (𝓞 K))
      rw [hs] at h1
      have hle : P.under (𝓞 K) ≤ q := Ideal.IsPrime.le_of_pow_le h1
      refine ⟨P, h_loc_542, Ideal.mul_le_left, ?_⟩
      exact Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle
    · obtain ⟨Q, h_monic_31, hQ, hQq⟩ := ih ha h2
      exact ⟨Q, h_monic_31, le_trans Ideal.mul_le_right hQ, hQq⟩

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
