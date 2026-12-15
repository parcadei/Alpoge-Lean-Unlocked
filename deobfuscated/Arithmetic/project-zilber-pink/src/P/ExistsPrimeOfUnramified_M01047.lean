import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.FixedFieldGaloisComm_M11268
import P.InertiaEqBotIffRamificationIdxEqOne_M90195
import P.FinitePrimesNormLe_M84776

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem exists_prime_of_unramified {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (automorphism_fixed_field σ)))
    (hw : w ∈ frobenius_prime_set_1 (automorphism_over_fixed_field σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (automorphism_fixed_field σ))) :
    ∃ Q ∈ frobenius_prime_set σ (Ideal.absNorm w.asIdeal), restrict_height_one_prime (automorphism_fixed_field σ) Q = w := by
  obtain ⟨Q, h_monic_31, h_mem_1677, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have h_loc_379 : Q.ramificationIdx (𝓞 (automorphism_fixed_field σ)) = 1 :=
    (inertia_eq_bot_iff_ramification_idx_eq_one (K := automorphism_fixed_field σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨h_mem_1677.symm⟩
  have h_loc_17510 : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, h_loc_379]
  have h_loc_18077 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [h_loc_17510] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := inertia_eq_bot_iff_ramification_idx_eq_one.mpr h_loc_18077
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← h_mem_1677, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (automorphism_fixed_field σ) ⧸ Q.under (𝓞 (automorphism_fixed_field σ))) := by
    rw [h_mem_1677, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have h_monic_23 : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (galois_action_apply σ (x : L)).symm
  refine ⟨⟨Q, h_monic_31.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, h_monic_23, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext h_mem_1677

end

end is_admissible_shift
end Deduction_1
