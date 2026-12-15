import P.EffectiveForm_M86554
import P.PadicComplexValuation_M58841

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition)

def valuation_locus_1 : Set F := {η | η ∈ X.R 2 0 ∧ frame_valuation X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.Pol_101 β, ∃ a' ∈ M.Pol_101 β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.adj_100 β) * a'}

structure IntegralModelGeneration : Prop where
  model : IntegralProjectiveFamily X b M
  sub : P ⊆ S.filtration_data_of_injective_cast
  gen : ∀ β : S.monodromy_comparison_condition, ∃ s ∈ X.R 3 0, frame_valuation X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, frame_valuation X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def linear_form_valuation_bound {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition),
  IntegralModelGeneration X b M P ∧ (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * drop (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P))
    (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.sum_nat_abs_coeff_le β ≤ y + ε

def PointSubgroupData : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → CompatibleReductionLift d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → translated_coordinate_estimate C.X a η = 0) →
    ∀ φ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 φ → (∀ b, linear_form_valuation_bound L C.X b.1 ξ (φ b)) → C.mem_level_three_of_related ≤ mul_volume_ball_le_lintegral_of_circle_average φ

end w_arith.ValuedFieldExtensions_5
