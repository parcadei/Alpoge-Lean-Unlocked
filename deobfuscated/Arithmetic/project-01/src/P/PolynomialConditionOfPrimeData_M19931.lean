module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

private theorem FrobeniusDerivation.frobenius_derivation_int_cast {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : FrobeniusDerivation p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.map_one_1)
  simpa [G] using DFunLike.congr_fun this n

theorem polynomial_condition_of_prime_data : polynomial_derivation_condition_6 := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have shear_error_le_max : ∀ i, FrobeniusDerivation p π 0 (F.scaled_derivation_value p π i) := fun i => frobenius_derivation_of_derivation π (F.part i)
  refine ⟨?_, shear_error_le_max, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' prime_measure_eq_3 b => ?_⟩
  · convert (hδ.expansion_const_mul (π W ^ p)).fg_adjoin_and_is_transcendence_basis
      (FrobeniusDerivation.pol_100 Finset.univ (fun i => δ (f i)) 0 _ fun i _ => shear_error_le_max i) using 1
    · simp
    · rfl
  · simp [ScaledCoordinateDerivations.scaled_derivation_value_1, ScaledCoordinateDerivations.scaled_derivation_value, F.part_eq_delta, apply_ite, zero_pow hp, mul_comm]
  · simp only [ScaledCoordinateDerivations.scaled_derivation_value, F.part_eq_delta]
    split_ifs <;> simp [zero_pow hp]
  · have hh := prime_measure_eq_3.fg_adjoin_and_is_transcendence_basis ((hδ.map x).expansion_const_mul ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, h_le_8342⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.frobenius_derivation_int_cast n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, h_le_8342, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ScaledCoordinateDerivations.scaled_derivation_value_1, ScaledCoordinateDerivations.scaled_derivation_value, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end w_arith.AbelianHeights_1.valuation_level_condition
