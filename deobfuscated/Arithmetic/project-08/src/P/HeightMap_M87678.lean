module
public import P.CountingScaleBounds_M90614
public import P.FiniteNormalizedQuadruplesOfHeightLe_M48678
public import P.DedekindExtensionBoundHolds_M59027
public import P.CardLinearRelationFiber_M95594
public import P.DedekindNumberFieldConditionHolds_M57585
public import P.DedekindNumberField_M92023
public import P.IntegerRingFieldProperty_M41916
public import P.PowerBasisDiscriminantEstimate_M41401
public import P.LogHeightNatCastLeFinrankMulLog_M52724
public import P.SumPlacesEqSumEmbeddings_M78099
public import P.NumberFieldAbsoluteValueConditionHolds_M72112
public import P.LogHeightEqSumOfUnitsOutside_M44756
public import P.LogHeightAlgebraMapEqFinrankMul_M91365

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
open NumberField Module IntermediateField AbcStatement_1 Height

namespace LocalHeightEstimates

theorem log_height_eq_finrank_mul_height_2 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem shifted_fraction_eval : w_arith.uniform_boundedness_of_preperiodic_points.number_ring_ideal_factorization_condition :=
  w_arith.uniform_boundedness_of_preperiodic_points.determinant_congruence_holds_1 w_arith.uniform_boundedness_of_preperiodic_points.dedekind_extension_bound_holds
    (w_arith.uniform_boundedness_of_preperiodic_points.dedekind_number_field w_arith.uniform_boundedness_of_preperiodic_points.small_vector_avoiding_hyperplanes
      w_arith.uniform_boundedness_of_preperiodic_points.dedekind_number_field_condition_holds_3)
    w_arith.uniform_boundedness_of_preperiodic_points.integer_ring_field_property_1 w_arith.uniform_boundedness_of_preperiodic_points.power_basis_discriminant_estimate

theorem bounded_degree_ramification_estimate (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using shifted_fraction_eval
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [log_height_eq_finrank_mul_height_2]
    have := hx t htT
    nlinarith) hT
  have hle : |C (finrank ℚ F)| * (finrank ℚ F : ℝ) ≤ ∑ e ∈ Finset.range (d + 1), |C e| * e :=
    Finset.single_le_sum (f := fun e : ℕ => |C e| * (e : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  calc Real.log |(discr F : ℝ)| ≤ C (finrank ℚ F) * (finrank ℚ F * (1 + H)) := hbound
    _ ≤ |C (finrank ℚ F)| * finrank ℚ F * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)

theorem galois_matrix_factorization_bound (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => w_arith.uniform_boundedness_of_preperiodic_points.finite_normalized_quadruples_of_height_le e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_4613 : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, log_height_eq_finrank_mul_height_2]
    constructor <;> intro h <;> nlinarith
  rw [h_loc_4613]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem height_map_2 (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.number_field_polynomial_reduction_2.log_height_algebra_map_eq_finrank_mul_4
    (w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.dedekind_integrality_of_absolute_values w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.absolute_value_comparison_holds_1
      w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.number_field_absolute_value_condition_holds_6) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end LocalHeightEstimates

theorem explicit_local_height_inequalities : LocalHeightEstimates :=
  ⟨LocalHeightEstimates.bounded_degree_ramification_estimate, LocalHeightEstimates.galois_matrix_factorization_bound, LocalHeightEstimates.height_map_2⟩

end w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
