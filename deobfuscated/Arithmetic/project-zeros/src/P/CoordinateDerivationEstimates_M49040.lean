module
public import P.SquareCornerBounds_M05641
public import P.UpZero_M08839
import P.ExistsFiniteFiberOffExceptionalSet_M92744

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UltrascaleBallData_1

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

def restricted_transcendental_parameter : TranscendentalParameter (residue_backward_orbit p.1.P) S.R := (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit p.1.P) (M := S.R))^[Q.b] Q.D.coordinate_derivation

def residue_transcendental_parameter : TranscendentalParameter (residue_backward_orbit p.1.P) S.R := (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit p.1.P) (M := S.R))^[Q.b'] Q.E.coordinate_derivation

theorem projective_residue_specialization (v : C) : ∃ s : prime_field_alg_closure p.1.P,
    (residue_backward_orbit p.1.P).up Q.b (s : OnePoint (prime_field_alg_closure p.1.P)) = Q.D.field_range_le_of_ratios_generate v ∧
      (residue_backward_orbit p.1.P).up Q.b' (s : OnePoint (prime_field_alg_closure p.1.P)) = Q.E.field_range_le_of_ratios_generate v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.field_range_map_eq, h1]
    rfl
  · rw [com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.field_range_map_eq, h2]
    show _ = ((p.1.ι (Q.E.integer_index_set.τ • Q.E.ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))
    rw [Q.measure_identity_1]

theorem residue_parameter_transcendental : Q.restricted_transcendental_parameter.transcendental_parameter_condition ∧ Q.residue_transcendental_parameter.transcendental_parameter_condition := by
  exact ⟨com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.frobenius_scaling_of_admissible _ Q.D.frobenius_scaling_of_admissible, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.frobenius_scaling_of_admissible _ Q.E.frobenius_scaling_of_admissible⟩

theorem coordinate_derivation_bound : Q.restricted_transcendental_parameter.coefficient_bound_of_algebraic_independence = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.coordinate_derivation.coefficient_bound_of_algebraic_independence ∧ Q.residue_transcendental_parameter.coefficient_bound_of_algebraic_independence = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
  exact ⟨com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.valuation_control_of_series_evaluation _ Q.D.frobenius_scaling_of_admissible, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.valuation_control_of_series_evaluation _ Q.E.frobenius_scaling_of_admissible⟩

theorem backward_orbit_bilinear_bound (y : S.R.F) : isi_100 Q.restricted_transcendental_parameter = isi_100 Q.D.coordinate_derivation ∧ isi_100 Q.residue_transcendental_parameter = isi_100 Q.E.coordinate_derivation ∧
    matrix_family_bilinear_form Q.restricted_transcendental_parameter (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) y) = matrix_family_bilinear_form Q.D.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) y) ∧
    matrix_family_bilinear_form Q.residue_transcendental_parameter (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) y) = matrix_family_bilinear_form Q.E.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) y) := by
  exact ⟨com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.witt_matrix_residue_comparison _ _, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.witt_matrix_residue_comparison _ _,
    com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.specialization_character_cast _ _ _, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.specialization_character_cast _ _ _⟩

theorem coordinate_derivation_estimates (s : OnePoint (prime_field_alg_closure p.1.P)) (z : S.R.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.restricted_transcendental_parameter =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit p.1.P).up Q.b s) z Q.D.coordinate_derivation ∧
      TranscendentalParameter.estimate_of_single_depth_weight s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.residue_transcendental_parameter =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit p.1.P).up Q.b' s) z Q.E.coordinate_derivation := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold restricted_transcendental_parameter
    rw [com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.local_weight_eq_mul_of_rank_eq, div_self (hP _), one_smul]
  · unfold residue_transcendental_parameter
    rw [com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.local_weight_eq_mul_of_rank_eq, div_self (hP _), one_smul]

end UltrascaleBallData_1

end ExtendedRiemannHypothesis_1.GaloisAction
