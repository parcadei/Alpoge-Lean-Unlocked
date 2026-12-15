import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436
import P.SumExEqIteDvd_M71685

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_character_of_galois_apply (hr : dirichlet_series_condition_1) (v : HeightOneSpectrum (𝓞 K)) :
    (ideal_character_of_galois_character (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have wed_100 : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_monic_31, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold ideal_character_of_galois_character
  rw [h]
  simp

theorem ideal_character_dirichlet_coefficient (hr : dirichlet_series_condition_1) (n : ℕ) :
    (ideal_character_of_galois_character (K := K) (L := L) hr 1).ideal_character_coefficient n = (DedekindSeries.number_field_von_mangoldt K n : ℂ) := by
  unfold IdealCharacterData.ideal_character_coefficient DedekindSeries.number_field_von_mangoldt
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ideal_character_of_galois_apply (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem ideal_character_series_of_dirichlet_condition (hr : dirichlet_series_condition_1) {s : ℂ} (hs : 1 < s.re) :
    (ideal_character_of_galois_character (K := K) (L := L) hr 1).ideal_character_series_1 s = dedekindZeta K s := by
  rw [IdealCharacterData.character_series_eq_exp _ hs, DedekindSeries.dedekind_zeta_eq_exp_lseries hs]
  congr 2
  funext n
  rw [ideal_character_dirichlet_coefficient (L := L) hr n]

end

end is_admissible_shift
end Deduction_1
