module
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.ArithmeticAction_M99538
public import P.PairedIntegralsEqDiagonal_M43883
public import P.IntCastInjectiveOfSevenLe_M09124
public import P.PrimeIdealExtensionStep_M92068
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime]

theorem gram_form_two_terms (v : ZMod p) :
    gram_form_eq_quadratic_of_sum p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => exists_geometric_bound_of_generators p 0 ω + v * exists_geometric_bound_of_generators p 1 ω := by
  rw [form_add_period, gram_form_smul]
  simp only [e, gram_single_eq]
  rfl

theorem basis_add_smul_ne_zero (v : ZMod p) : (e p 0 + v • e p 1 : finite_coordinate_space p) ≠ 0 := by
  intro h
  have := congrArg (fun f : finite_coordinate_space p => f 0) h
  simp [e] at this

theorem uniformization_projective_transform (v : ZMod p) : siegel_uniformization_1 fun ω => exists_geometric_bound_of_generators p 0 ω + v * exists_geometric_bound_of_generators p 1 ω := by
  rw [← gram_form_two_terms]
  exact PrimeMeasureEstimates_1.uniformization_slice (basis_add_smul_ne_zero v)

theorem siegel_uniformization_of_generators : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators p 0) (exists_geometric_bound_of_generators p 1)) := by
  have h := PrimeMeasureEstimates_1.uniformization_of_pair_transform (p := p) (ι := Function.Embedding.refl ℕ) PrimeMeasureEstimates_1.linear_independent_pair
  simpa only [e, gram_single_eq, Function.Embedding.refl_apply] using h

theorem affine_residue_estimate {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (v : ZMod p) :
    ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.indicator_transform_at_six γ fun ω => exists_geometric_bound_of_generators p 0 ω + v * exists_geometric_bound_of_generators p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (basis_add_smul_ne_zero v), gram_form_two_terms]

end com_125
