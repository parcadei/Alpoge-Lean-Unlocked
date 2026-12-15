import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace arithmetic_matrix_specialization_condition

variable {ι : Type} {dep : ι → ℕ}

def normalized_weight_value {R : Type} [One R] (u : ι → R) : NormalizedWeightCoordinates dep → R
  | (_, false) => 1
  | (β, true) => u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)

theorem is_unit_weighted_product {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : NormalizedWeightCoordinates dep) :
    IsUnit (normalized_weight_value u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem lifted_basis_unit_row_scale {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (witt_vector_ring p))
    (c : σ → witt_vector_ring p) (hc : ∀ α, IsUnit (c α)) (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IntegralDifferentialBasis
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end arithmetic_matrix_specialization_condition

open arithmetic_matrix_specialization_condition in
theorem residue_finiteness_1 : disjoint_index_blocks_core_hypothesis := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => normalized_weight_value u α * P.2 (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep) α l),
    lifted_basis_unit_row_scale _ _ (is_unit_weighted_product hu) (((hR K).1 (NormalizedWeightCoordinates dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α l => normalized_weight_value u α * P.2 (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep) α l)) =
      Matrix.of fun α l => normalized_weight_value u α * P.2 (normalized_weight_polynomial K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.exists_fraction_of_adjoin_eq, normalized_weight_polynomial, normalized_weight_value, ← hy]
      ring
    · rfl
  simp only [weighted_residue_subobject, specializes_of_normalized_monomials, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).exists_nonsingular_derivative_matrix.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (is_unit_weighted_product hu))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
