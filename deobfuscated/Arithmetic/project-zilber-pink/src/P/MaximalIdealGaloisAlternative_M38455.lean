import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.InertiaEqBot_M46765
import P.MaximalIdealSubgroupCondition_M34496
import P.FrobeniusRootOfUnity_M68724

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem maximal_ideal_galois_alternative {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_loc_2301 : ¬ ideal_galois_condition K M p) :
    frobenius_scaling_of_pow_mem_subring K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with h_loc_13165
  constructor
  · intro hF
    obtain ⟨P', h_arg_13294, h_arg_1999⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := maximal_ideal_subgroup_condition hab D hp h_loc_2301 hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, h_loc_1119, h_mem_1963⟩
    have h_loc_14659 : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← h_mem_1963]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have eva_108 : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le eva_108 hle).symm
    have : P.LiesOver p := ⟨h_loc_14659.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [h_mem_1963] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have has_independent_restrictions : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective has_independent_restrictions (by simpa using h2.symm))
    obtain ⟨Q, h_loc_17785, h_loc_1754⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have h_ne_zero_467 : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, h_loc_14659]
    have : Q.IsPrime := h_loc_17785.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := exists_prime_above hab hp h_loc_2301 Q h_ne_zero_467
    have hmem := galois_tower_prime_relation Q σ hσ (frobenius_scaling_of_pow_mem_subring K M p) hτ
    rw [hQP, hf, pow_one, inertia_eq_bot_1 h_loc_2301 Q h_ne_zero_467, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← h_loc_13165,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end two_operator_vanishing_principle

end Deduction_1
