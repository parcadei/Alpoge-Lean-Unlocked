module
public import P.UltrascaleValuationFamily_M97227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_family_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {k : residue_coordinate_space} {is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators}
    (hk : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) (h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α)
    (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (h_mem_1894 : analytic_continuity_principle_1.Is (fun o α => W α o))
    (h_arg_913 : analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o))
    (h_arg_9179 : is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ matrix_family_bilinear_form (analytic_continuity_principle_1.top (w.A.res p.1.P)) (weighted_residue_coordinate w p X pos t) := by
  have h_le_2645 : Indep (fun o γ => X γ o) (fun o α => W α o) := (uniform_pair_iff.1 hG.inherited_identity).2.2
  have h_loc_5629 : ∀ α, matrix_family_bilinear_form (analytic_continuity_principle_1.top (w.A.res p.1.P)) (t α • witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (residue_coordinates p (X (pos α))) := by
      refine h_le_2645.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, h1]
    rw [h_mem_1894.top, matrix_family_bilinear_form_smul_right, (independent_sum_and_orthogonality hI).2, mul_zero]
  have hsum := sum_bilinear_form_le (analytic_continuity_principle_1.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (X (pos α))))
  simp only [h_loc_5629, Finset.sum_const_zero] at hsum
  simpa [weighted_residue_coordinate, exists_iterate_close_to_constant] using hsum

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
