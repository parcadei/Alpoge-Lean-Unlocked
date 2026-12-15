import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.SumExEqIteDvd_M71685
import P.IdealCharacterOfGaloisApply_M67685
import P.ExistsEmbeddingConjugation_M28464
import P.ZetaEqProdIdealCharacters_M90985
import P.GammaFactorRealComplexDecomposition_M59294

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem abelian_discriminant_quotient_formula (hFE : dirichlet_series_condition) (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (dimension_eq : F 1 = fun s =>
      DedekindSeries.column_minor_polynomial hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (ideal_character_of_galois_character hr ψ).ideal_character_series s * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 s)
    (s : ℂ) : ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, F ψ s = DedekindSeries.column_minor_polynomial hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have h_lt_325 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have ten_101 : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, F ψ z = DedekindSeries.column_minor_polynomial hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ sum_ex_eq_ite_dvd_1 K L := by simp [sum_ex_eq_ite_dvd_1]
    have h_mem_588 : ∏ ψ ∈ (sum_ex_eq_ite_dvd_1 K L).erase 1, F ψ z = ∏ ψ ∈ (sum_ex_eq_ite_dvd_1 K L).erase 1,
        (ideal_character_of_galois_character hr ψ).ideal_character_series z * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have bounded_field_representation_one : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((ideal_character_of_galois_character (K := K) (L := L) hr 1).ideal_character_series z *
          (ideal_character_of_galois_character (K := K) (L := L) hr 1).ideal_character_series_1 z) := by
      rw [dimension_eq]
      simp only
      rw [DedekindSeries.completed_zeta_formula hFE K hz, ideal_character_series_of_dirichlet_condition hr hz, IdealCharacterData.ideal_character_series,
        ideal_galois_character_series hr, ← ten_101 z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, h_mem_588, bounded_field_representation_one, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (ideal_character_of_galois_character hr ψ).ideal_character_series z * (ideal_character_of_galois_character hr ψ).ideal_character_series_1 z) h1,
      Finset.prod_mul_distrib, ideal_character_series_eq_gamma_product hr hab z, ← zeta_eq_prod_ideal_characters hr hab hz,
      DedekindSeries.completed_zeta_formula hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [dimension_eq]
      refine (DedekindSeries.differentiable_column_minor_polynomial hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero h_lt_325 hK0)
    · exact (hF ψ h).1
  have h_loc_13903 : Differentiable ℂ (fun z => ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have h_loc_13445 := DedekindSeries.differentiable_column_minor_polynomial hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, F ψ z) =ᶠ[nhds (2 : ℂ)] DedekindSeries.column_minor_polynomial hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => h_loc_13903.analyticAt z) (fun z _ => h_loc_13445.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end is_admissible_shift
end Deduction_1
