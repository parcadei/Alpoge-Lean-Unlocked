import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.InertiaEqBotIffRamificationIdxEqOne_M90195

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem ideal_galois_iff_inertia_ne_bot (Q : Ideal (𝓞 M)) [Q.IsMaximal] :
    ideal_galois_condition K M (Q.under (𝓞 K)) ↔ Q.inertia Gal(M/K) ≠ ⊥ := by
  constructor
  · rintro ⟨Q', h_monic_22, h_arg_14027, h_arg_12223⟩
    have : Q'.IsPrime := h_monic_22.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q Q'
      h_arg_14027.symm
    intro hbot
    apply h_arg_12223
    rw [hg, Ideal.inertia_smul, hbot, Subgroup.map_bot]
  · intro h
    exact ⟨Q, inferInstance, rfl, h⟩

theorem character_frobenius_eq (χ : Gal(M/K) →* ℂˣ) {Q : Ideal (𝓞 M)} [Q.IsMaximal] {τ : Gal(M/K)}
    (hQ : ¬ ideal_galois_condition K M (Q.under (𝓞 K))) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    χ (frobenius_scaling_of_pow_mem_subring K M (Q.under (𝓞 K))) = χ τ := by
  have hI : Q.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hQ ((ideal_galois_iff_inertia_ne_bot Q).2 h)
  have hex : ∃ σ : Gal(M/K), ∃ Q' : Ideal (𝓞 M), Q'.IsMaximal ∧
      Q'.under (𝓞 K) = Q.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ Q' :=
    ⟨τ, Q, inferInstance, rfl, hτ⟩
  unfold frobenius_scaling_of_pow_mem_subring
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_monic_22, h_arg_14027, hσ⟩ := hex.choose_spec
  have : Q'.IsPrime := h_monic_22.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q' Q h_arg_14027
  have h2 := hσ.conj g
  rw [← hg] at h2
  have hcj : g * hex.choose * g⁻¹ = τ := by
    have hm := h2.mul_inv_mem_inertia hτ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact hm
  rw [← hcj, map_mul, map_mul, map_inv, mul_comm (χ g) (χ _), mul_inv_cancel_right]

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
