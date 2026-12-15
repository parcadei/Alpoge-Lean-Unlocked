import P.DifferentialWeierstrassCoordinates_M32608
import P.ExistsBaseCoordinatesOfGaloisStableLin_M57966
import P.ExistsMaximalIdealOfValuation_M21504

set_option autoImplicit false
namespace UniformBounds_1
theorem exists_base_coordinates_of_galois_stable_line : valuation_extension_hypothesis_5 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J definable_iterate_growth_bounds r h_loc_3649 restricted_exponent_type ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, abv_100⟩ := ThetaLevelHypotheses.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.value_direct_sum_ge_log_card f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := ThetaLevelHypotheses.exists_base_coordinates_of_galois_stable_line c.lin h2 h3 (fun a => D (.inl a)) h4 h5 abv_100 definable_iterate_growth_bounds r h_loc_3649 restricted_exponent_type ch cl ((ThetaLevelHypotheses.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (ThetaLevelHypotheses.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end UniformBounds_1
