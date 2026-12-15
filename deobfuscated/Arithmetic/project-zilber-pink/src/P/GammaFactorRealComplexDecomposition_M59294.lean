import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.SumExEqIteDvd_M71685
import P.CardCharacterGroupEq_M59208
import P.ComplexPlacesExtensionFormula_M29738

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem gamma_factor_real_complex_decomposition {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K) (s : ℂ) :
    c.ideal_character_series s = Gammaℝ s ^ (nrRealPlaces K - c.real_places.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.real_places.card + nrComplexPlaces K) := by
  unfold IdealCharacterData.ideal_character_series
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_character_series_eq_gamma_product (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).ideal_character_series s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [gamma_factor_real_complex_decomposition]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (sum_ex_eq_ite_dvd_1 K L).card = Nat.card Gal(L/K) := card_character_group_eq hab
  have hS := complex_places_extension_formula hr hab
  have hle : ∀ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).real_places.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (ideal_character_of_galois_character hr ψ).real_places
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have exists_weighted_homogeneous_monic_relation : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have h_loc_22745 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, ((ideal_character_of_galois_character hr ψ).real_places.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have h_loc_21736 : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, ((nrRealPlaces K - (ideal_character_of_galois_character hr ψ).real_places.card +
      nrComplexPlaces K) + (ideal_character_of_galois_character hr ψ).real_places.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at h_loc_21736
  have h1 : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (nrRealPlaces K - (ideal_character_of_galois_character hr ψ).real_places.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← h_loc_22745] at exists_weighted_homogeneous_monic_relation
    rw [← hK, ← hL] at exists_weighted_homogeneous_monic_relation
    generalize ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (nrRealPlaces K - (ideal_character_of_galois_character hr ψ).real_places.card +
      nrComplexPlaces K) = X at h_loc_21736 ⊢
    generalize ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).real_places.card = S at h_loc_21736 hS
    generalize Nat.card Gal(L/K) = n at h_loc_21736 hS exists_weighted_homogeneous_monic_relation
    generalize nrRealPlaces L = a at exists_weighted_homogeneous_monic_relation ⊢
    generalize nrComplexPlaces L = b at exists_weighted_homogeneous_monic_relation hS ⊢
    generalize nrRealPlaces K = c at exists_weighted_homogeneous_monic_relation h_loc_21736
    generalize nrComplexPlaces K = d at exists_weighted_homogeneous_monic_relation h_loc_21736 hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at exists_weighted_homogeneous_monic_relation
    rw [e2] at h_loc_21736
    generalize n * c = not_countable_image_ball at exists_weighted_homogeneous_monic_relation h_loc_21736
    generalize n * d = nd at exists_weighted_homogeneous_monic_relation h_loc_21736 hS
    omega
  rw [h1, h2]

end

end is_admissible_shift
end Deduction_1
