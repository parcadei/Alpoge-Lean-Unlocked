import P.ModelLiftingPrinciples_M89658
import P.LogarithmicBoundData_M65696

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition

private theorem uniform_criterion_refl {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

private theorem locality_of_linear_combination {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum)
    (int_109 : ∀ α, PrimeLocalAnalysis.Loc (Z α)) (β : τ) : PrimeLocalAnalysis.Loc (cont_diff_at_complex_linear_apply φ Z β) :=
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp fun v => φ v β

theorem finite_weight_bound : disjoint_blocks_core_bound := by
  intro X _ _ _ σ _ Z pt int_109
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_15387, h_arg_12723,
    -, -, -, -, -⟩ := E.RationalUltrascale.logarithmic_bound_data.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact uniform_criterion_refl Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : uniform_polynomial_criterion (permute_configuration g (permute_configuration g' Z)) (permute_configuration g (cont_diff_at_complex_linear_apply φ' Z)) p' :=
        h_arg_14450 _ _ _ g (fun α => (int_109 α).prime_power_lift_condition_reindex g') (locality_of_linear_combination φ' Z int_109) hg'
      have h2 : uniform_polynomial_criterion (cont_diff_at_complex_linear_apply φ' (permute_configuration g Z)) (cont_diff_at_complex_linear_apply φ' (cont_diff_at_complex_linear_apply φ Z)) p :=
        h_arg_6218 (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_arg_12723 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ exists_specialization_aeval_ne_zero ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • exists_specialization_aeval_ne_zero) exists_specialization_aeval_ne_zero ≤ dist (g • exists_specialization_aeval_ne_zero) (g • pt) + (dist (g • pt) pt + dist pt exists_specialization_aeval_ne_zero) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist exists_specialization_aeval_ne_zero pt + (dist (g • pt) pt + dist pt exists_specialization_aeval_ne_zero) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt exists_specialization_aeval_ne_zero := by rw [dist_comm exists_specialization_aeval_ne_zero pt]; linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
