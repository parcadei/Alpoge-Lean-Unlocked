module
public import P.Closed_M69270
public import P.DetUpdateRowEqSignMulDet_M57506
public import P.PowMulMemOfLe_M90084
public import P.ExistsUniformIntegralPowerDiv_M63277
public import P.ExistsValuationDerivationOfNotIntegral_M62798

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem matrix_submodule_bound_1 : ideal_factorization_condition_4 := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ dif_105 h_loc_6512
  refine exists_uniform_integral_power_div A _ dif_105 s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine exists_integral_power_div_of_inverse_integral A (dif_105 I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have h_loc_6049 : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, h_loc_7349⟩ := exists_valuation_derivation_of_not_integral _ h_loc_6049
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact h_loc_7349 (coordinate_span_denominator_bound D A w s f hw h_loc_6512 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end Corollaries_1.GeneratedCotangent_1
