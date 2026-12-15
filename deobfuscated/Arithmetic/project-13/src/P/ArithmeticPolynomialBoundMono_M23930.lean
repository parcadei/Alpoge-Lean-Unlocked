import P.CutOutInWeight_M90938
import P.Sized_M19029
import P.ProjectiveImageCriterion_M00680
import P.DedekindFactorialBoundContextCondition_M08586
import P.PlaceSelectionHeightInequality_M18404

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open w_arith.V w_arith.AllDegreesForm_1 NumberField

namespace iterate_field_degree_condition

theorem arithmetic_polynomial_bound_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : arithmetic_polynomial_bound_condition_1 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : arithmetic_polynomial_bound_condition_1 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (translated_modular_norm.integer_invariant_nonneg _)).trans ((h2 i).1.2 a)

end iterate_field_degree_condition

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
