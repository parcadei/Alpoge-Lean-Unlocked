import Mathlib
import P.CubicSplittingHeightData_M33870
import P.DistinguishedFinitePlaces_M35599
import P.MulNeBotAndCoprime_M51015

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem galois_index_inclusion : distinguished_finite_places_1 K M m ⊆ distinguished_prime_ideals K M m := by
  rintro v ⟨hvm, Q, hQ, h_loc_18077⟩
  refine ⟨hvm, 1, 1, ⊤, Q, ideal_condition_one_1 m, ideal_condition_one_1 m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at h_loc_18077
    exact v.ne_bot h_loc_18077.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra eva_108
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le eva_108 le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have wed_100 : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← h_loc_18077]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le wed_100 hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, h_loc_18077]
    simp

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
