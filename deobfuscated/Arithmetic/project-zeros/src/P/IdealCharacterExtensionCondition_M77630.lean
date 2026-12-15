import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.CharacterExtensionCondition_M60344

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem ideal_character_extension_condition (h_loc_17024 : Statement_3) {K : Type} [Field K] [NumberField K]
    {c : IdealCharacterData K} {M : Type} [Field M] [NumberField M] (h : character_extension_condition c M) : c.four_coordinate_relation := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_ne_zero_894, local_valuation_transfer_of_variable_family⟩ := h
  obtain ⟨Z, h_diff_52, h_loc_625, h_arg_12290⟩ := h_loc_17024 M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs pairing_sub_left
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul h_diff_52)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have exi_115 : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [h_loc_625 t ht', local_valuation_transfer_of_variable_family t ht', sub_self]
  have house_zero_2 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) exi_115 (Set.mem_univ s)
  simp only [Pi.zero_apply, pairing_sub_left, zero_mul, zero_sub, neg_eq_zero] at house_zero_2
  have h_le_7113 : Z s = 0 := (mul_eq_zero.mp house_zero_2).resolve_left (h_ne_zero_894 s hs)
  exact h_arg_12290 s hs h_le_7113

end

end Deduction_1.IdealSeries
