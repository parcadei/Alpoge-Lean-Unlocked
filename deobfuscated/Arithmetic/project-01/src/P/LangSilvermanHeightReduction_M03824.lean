module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma period_evaluation_compatibility (hθ : exists_ne_zero_theta_value) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
    (hρ : period_evaluation_compatible L i τ M F ρ) (d : Der_100 g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ period_relation_ideal L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have house_zero_2 := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at house_zero_2
  exact hz (congrFun house_zero_2 z)

theorem lang_silverman_height_reduction : lang_silverman_height_condition := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have com_102 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (standard_derivation_conditions hM)) = 0 at com_102
  rcases div_eq_zero_iff.mp com_102 with hc | h0
  · exact period_evaluation_compatibility hθ hτ hρ c hc
  · exact period_evaluation_compatibility hθ hτ hρ _ h0

end w_arith.AbelianHeights_1
