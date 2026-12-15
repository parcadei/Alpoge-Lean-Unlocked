import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.RelativeDerivation
open has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem commute_or_bounded_common_multiple {D : Isr_100 k F} (hD : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1 ≤ D.degree) :
    (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := exists_prescribed_valuation_values (k := k) (F := F)
  have c := hW.iff_exists_bounded_block_data
  obtain ⟨t, ht, -⟩ := Mie_100.ex (k := k) (F := F)
  have d := c.finrank_adjoin_le_card_of_galois_labels.1
  have z : lie_residual_commutes (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [lie_residual_commutes, (ValuationExtension_1.TranscendentalParameter.mk ht).space_eq_bot_of_negative_degree this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : Isr_100 k F} (hE : E ≤ D) (h : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1 ≤ E.degree) {α : PadicComplexValuation k F → F}
    (hα : α ∈ period_map_absolute_value_bound D) : ∃ x ∈ galois_double_theta_translate D, (α - fun _ => x) ∈ period_map_absolute_value_bound E := by
  have top := derivation_submodule_eq_top (commute_or_bounded_common_multiple h)
  have m : (⟨α, D, hα⟩ : valuation_algebra_map k F) ∈ derivation_submodule E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := mem_iff_sub_const_bounded.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ period_map_absolute_value_bound D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (relative_derivation_bound_mono hE hf)

end w_arith.UniformTestBounds.RelativeDerivation

namespace w_arith.UniformTestBounds

theorem normalized_moments_of_tests (_h : TestHypotheses) : NormalizedMomentBounds := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => RelativeDerivation.commute_or_bounded_common_multiple hD, fun D E hE h α hα => RelativeDerivation.approx hE h hα⟩

end w_arith.UniformTestBounds
