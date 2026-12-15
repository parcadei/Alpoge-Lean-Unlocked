import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

private lemma coeff_eq_sum_ideals (c : IdealCharacterData K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold IdealCharacterData.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma card_coordinate_extension (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem zeta_coeff_eq_card_ideals (n : ℕ) :
    (tendsto_of_flat_valuation_transfer K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_eq_sum_ideals, card_coordinate_extension]
  simp [IdealCharacterData.tendsto_of_flat_valuation_transfer]

theorem trivial_ideal_series_eq_dedekind_zeta (s : ℂ) : (tendsto_of_flat_valuation_transfer K).ideal_character_series_1 s = dedekindZeta K s := by
  simp only [IdealCharacterData.ideal_character_series_1, dedekindZeta]
  congr 1
  funext n
  exact zeta_coeff_eq_card_ideals n

theorem zeta_gamma_factor_eq_prod (s : ℂ) :
    (tendsto_of_flat_valuation_transfer K).ideal_character_series s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [IdealCharacterData.ideal_character_series, IdealCharacterData.tendsto_of_flat_valuation_transfer]

theorem extension_valuation_ideal_character : (tendsto_of_flat_valuation_transfer K).ideal_character_condition := fun _ _ _ => rfl

theorem norm_weierstrass_series_coeff_le (c : IdealCharacterData K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_eq_sum_ideals, card_coordinate_extension]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem sixth_power_inverse_identity (c : IdealCharacterData K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end IdealCharacterData

end Deduction_1
