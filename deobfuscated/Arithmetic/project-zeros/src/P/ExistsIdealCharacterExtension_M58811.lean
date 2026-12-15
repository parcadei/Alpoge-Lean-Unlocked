import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.CharacterExtensionCondition_M60344
import P.CharacterSpanSqEqOne_M78780
import P.ExistsAbelianGaloisExtension_M24001
import P.ExistsIdealCharacterExtension_M87949
import P.ExistsExtensionOfFiniteOrder_M63840
import P.IdealCharacterAnalyticCondition_M18136
import P.NumberFieldDifferentialConditionMono_M91847
import P.AbelianNormCharacterSeries_M13969
import P.InertiaEqBot_M46765
import P.ErhDirichletSeriesCondition_M38374
import P.ExtendedRhDirichletSeriesCondition_M54508

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_ideal_character_extension_2 {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), character_extension_condition c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := ideal_character_finite_order c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := exists_abelian_galois_extension K hn
  obtain ⟨c', orbit_height, hc'⟩ := exists_ideal_character_extension hK' c
  have h_loc_22863 : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have eva_108 : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have blo_104 : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have h_mem_999 : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply eva_108
      rw [hc' I]
      exact (c.eq_zero_iff _ blo_104).mpr hnc
    rw [hc' I, pow_mul, hc _ blo_104 h_mem_999, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := exists_extension_of_finite_order hn hζ c' h_loc_22863
  have hr : dirichlet_series_condition_1 := Deduction_1.erh_dirichlet_series_condition
  have hhk : ideal_character_series_continuation := Deduction_1.extended_rh_dirichlet_series_condition
  have h_loc_19329 : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (is_admissible_shift.ideal_character_of_galois_character hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨h_loc_2301, com_102⟩ := hψ p hp hap
    obtain ⟨Q, h_loc_17785, h_arg_8⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := h_arg_8.over.symm
    have combine_arithmetic_bounds := two_operator_vanishing_principle.inertia_eq_bot_1 h_loc_2301 Q hQ
    have hσ := two_operator_vanishing_principle.exists_prime_above hab hp h_loc_2301 Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K' L p) hσ
    have h_exists_120 : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [combine_arithmetic_bounds, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos h_exists_120, hQ] at hd
    rw [com_102]
    exact hd.symm
  have height_ratio_le : character_extension_condition c' L :=
    number_field_differential_condition_mono hhk a ha h_loc_19329 (ideal_character_analytic_condition hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, abelian_norm_character_series hr hhk hab' c c' hc' height_ratio_le⟩

end

end Deduction_1.IdealSeries
