import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.WeightedSeriesTerm_M01456
import P.SumExEqIteDvd_M71685
import P.IdealCharacterSeriesSummable_M64436
import P.TwoLeAbsNormMaximalIdeal_M13335
import P.DedekindZetaParameters_M70521
import P.ReEqHalfOfZero_M21735
import P.IdealCharacterOfGaloisApply_M67685
import P.IdealCharacterNontrivial_M08902
import P.ArchimedeanPlaceCountFormula_M79027
import P.ExistsDirichletGrowthBound_M55706
import P.RelativeDiscriminantTwist_M32734
import P.AbelianDiscriminantQuotientFormula_M95939

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem exists_galois_l_series_family (hFE : dirichlet_series_condition) (h_loc_17024 : Statement_3) (hhk : ideal_character_series_continuation)
    (h_loc_11950 : completed_function_growth_condition) (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ sum_ex_eq_ite_dvd_1 K L, Core.dirichlet_series_bound (F ψ) (ideal_character_of_galois_character hr ψ).ideal_character_coefficient
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.l_series_condition (fun s => ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (ideal_character_of_galois_character hr ψ).ideal_character_series s * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 s :=
    fun ψ hψ => exists_dirichlet_growth_bound hhk h_loc_11950 _ (ideal_character_nontrivial hr hab hψ)
  let constraint_indicator_product : ℂ → ℂ := fun s =>
    DedekindSeries.column_minor_polynomial hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then constraint_indicator_product else (hex ψ h).choose
  have continuous_matrix_eq : G 1 = constraint_indicator_product := by simp [G]
  have h_loc_24078 : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have height_bound_prod : ∀ s, ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, G ψ s = DedekindSeries.column_minor_polynomial hFE L s :=
    abelian_discriminant_quotient_formula hFE hr hab G continuous_matrix_eq (fun ψ h => by
      rw [h_loc_24078 ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : IdealCharacterData K, c.real_places.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (ideal_character_of_galois_character hr ψ).real_places.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (ideal_character_of_galois_character hr ψ).real_places.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [continuous_matrix_eq]
      have hc : (ideal_character_of_galois_character hr (1 : Gal(L/K) →* ℂˣ)).ideal_character_coefficient =
          fun n => (DedekindSeries.number_field_von_mangoldt K n : ℂ) := funext (ideal_character_dirichlet_coefficient hr)
      rw [hc]
      exact relative_discriminant_twist h_loc_17024 hFE h_loc_11950 K L
    · simp only [h, ite_false]
      rw [h_loc_24078 ψ h]
      obtain ⟨hd, h_loc_24133, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, h_loc_24133, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : DedekindSeries.column_minor_polynomial hFE L s = 0 := by
          rw [← height_bound_prod s]
          exact Finset.prod_eq_zero hψ (by rw [h_loc_24078 ψ h]; exact hs)
        exact DedekindSeries.re_eq_half_of_zero h_loc_17024 hFE L h0
      · intro n
        have h1 := IdealCharacterData.norm_ideal_character_coefficient_le (ideal_character_of_galois_character hr ψ) n
        have h2 := DedekindSeries.field_degree_le_von_mangoldt (K := K) n
        have hsum : nrRealPlaces K - (ideal_character_of_galois_character hr ψ).real_places.card + nrComplexPlaces K +
            ((ideal_character_of_galois_character hr ψ).real_places.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (ideal_character_of_galois_character hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have exi_115 : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (ideal_character_of_galois_character hr ψ).ideal_character_series z * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (ideal_character_of_galois_character hr ψ).ideal_character_series z * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 z) s := by
          simp only [logDeriv_apply, exi_115.deriv_eq, exi_115.eq_of_nhds]
        rw [hl]
        exact archimedean_place_count_formula (ideal_character_of_galois_character hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (ideal_character_of_galois_character hr ψ); omega
  · intro s
    simp only [height_bound_prod]
    exact DedekindSeries.galois_valuation_of_column_minor hFE L s

end

end is_admissible_shift
end Deduction_1
