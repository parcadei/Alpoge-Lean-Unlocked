import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.FrobeniusRootOfUnity_M68724
import P.InertiaEqBot_M46765

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem galois_primitive_root_action {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_loc_9240 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (h_loc_2301 : ¬ ideal_galois_condition K L p) (h_arg_5511 : ¬ ideal_galois_condition K L' p) :
    (frobenius_scaling_of_pow_mem_subring K L' p).restrictNormal L = frobenius_scaling_of_pow_mem_subring K L p ∧ frobenius_scaling_of_pow_mem_subring K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, h_loc_1119, h_arg_6814⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := h_arg_6814.over.symm
  have hσ := exists_prime_above hab' hp h_arg_5511 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := galois_tower_prime_comparison (F := L) P (frobenius_scaling_of_pow_mem_subring K L' p) hσ
    have h_loc_14332 : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have combine_arithmetic_bounds := inertia_eq_bot_1 h_loc_2301 (P.under (𝓞 L)) h_loc_14332
    have h2 := galois_eq_of_trivial_inertia hab (P.under (𝓞 L)) combine_arithmetic_bounds _ h1
    rw [h_loc_14332] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := frobenius_root_of_unity (frobenius_scaling_of_pow_mem_subring K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem galois_tower_primitive_root {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_loc_9240 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply h_loc_9240
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end two_operator_vanishing_principle

end Deduction_1
