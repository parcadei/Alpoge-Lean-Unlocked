module
public import P.PolynomialDegreeBound_M39842

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2

namespace polynomial_presentation_of_valuation

variable {K : Type} [Field K] [CharZero K]

theorem derivation_eq_zero_of_mem_bot (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_smul_derivation_apply_1 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end polynomial_presentation_of_valuation

open polynomial_presentation_of_valuation in
theorem polynomial_coefficient_condition_holds : polynomial_presentation_of_valuation := by
  intro h_arg_3723 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (h_arg_3723 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sum_smul_derivation_apply_1, derivation_eq_zero_of_mem_bot d hx]
    simp [derivation_eq_zero_of_mem_bot _ hx]
  · rw [Derivation.sub_apply, sum_smul_derivation_apply_1]
    simp [𝒢.dual]

end w_arith.V.number_field_polynomial_2
