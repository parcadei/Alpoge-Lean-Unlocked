module
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.WeightedFiberComparison_M05796
public import P.ScaledEntropyErrorLeInvPow_M44968

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε τ' h : ℝ} (J : w.EquivariantApproximation ω β q n a R B e τ ε) (ha : nonnegative_function_family_bound n a)
    (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.EquivariantApproximation ω β q n a R B (e + 4 * int_to_lex_product (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ int_to_lex_product t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.preserved_under_nonneg_shift, J.fix,
    fun X hX => FlatUltrafilterModel.WeightedFiberEstimate.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (J.names X hX) le_rfl ?_
  intro P hP blo_104 E hE
  have h_le_4907 : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, h_loc_16118⟩ := exists_prime_power_coordinate_pair w (hω hP) (n := n) (β := β) hX
  have h_ne_zero_84 : w.prime_power_lift_condition_1 P n τ E₀ (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := h_loc_16118.mono (by push_cast; exact hq P hP)
  have eva_108 : thi_100 (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.approximation_disagreement_bound h_ne_zero_84]
  have hU : ∀ F : characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 F → siegel_uniformization_1 fun o (_ : Unit) => F o := fun F hF => by
    have h' := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.exists_derivation_over_algebraic_extension.weighted_residue_comparison P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast harnack_imaginary_part m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.eventually_norm_sub_fderiv_le_second_variable) (hU E₀ h_loc_16118.eventually_norm_sub_fderiv_le_second_variable) (by linarith) hτ' (fun _ => eva_108)
  have h_loc_6740 : ∀ F : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun _ => a) F = w.exists_derivation_over_algebraic_extension.con_100 P n a (F ()) := by
    intro F
    simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, Finset.univ_unique]
    exact finset_sum_character_singleton _ _
  rw [h_loc_6740, h_loc_6740] at hd
  have hk : int_to_lex_product (2 * τ') (n * Real.log P) ≤ int_to_lex_product (2 * τ') h := by
    unfold int_to_lex_product
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E)
      ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E₀) + dist (w.exists_derivation_over_algebraic_extension.con_100 P n a E₀) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) :=
        dist_triangle _ _ _
    _ ≤ e + 4 * int_to_lex_product (2 * τ') h := by
      rw [dist_comm (w.exists_derivation_over_algebraic_extension.con_100 P n a E₀)]
      have := blo_104 E₀ h_ne_zero_84
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end com_125.Field.Quantitative_1
