module

public import P.EvaluationConditionSmul_M42866
public import P.CoordinateExtensionFamilyBound_M95133
public import P.ExistsWittCoordinateParameters_M79479
public import P.WittParameterPos_M91148
public import P.ExistsAuxiliaryPolynomialBound_M73081

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_change_residue_distance (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds w) := by
  intro κ k
  obtain ⟨k', c₁, h_loc_7541⟩ := coordinate_extension_family_bound_1 (L := L) (κ + 1) k
  obtain ⟨c₂, h_loc_13445⟩ := galois_weight_bounds hH k'
  obtain ⟨c₃, h_loc_9256⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨c₄, h_loc_13343⟩ := exists_auxiliary_polynomial_with_height_bound (L := L) κ
  obtain ⟨h_loc_8047, h_le_5518⟩ := NumberFieldProbability.exists_witt_coordinate_parameters (L := L)
  obtain ⟨c₆, h_loc_6854⟩ := NumberFieldProbability.exists_auxiliary_polynomial_bound hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_loc_8047 c₆)))), ?_⟩
  intro E hE F hM w j hw1 h_loc_4901
  refine ⟨?_, h_loc_6854 E (AffineRelationSystem.mono (by simp) hE) F hM w j hw1 h_loc_4901⟩
  obtain ⟨h_loc_15316, h_le_8100, -, -⟩ := h_loc_9256 E (AffineRelationSystem.mono (by simp) hE) F
  obtain ⟨h_arg_10190, -⟩ := h_loc_13445 E (AffineRelationSystem.mono (by simp) hE) F
  obtain ⟨h_le_8740, -, h_loc_6445⟩ := h_loc_13343 E (AffineRelationSystem.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, h_loc_13789, h_arg_2944⟩ := h_le_5518 E (AffineRelationSystem.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.one_le_m
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_loc_17113 : (F.m : ℝ) ≤ E.Z := F.m_le_z
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have hlo_128 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h_loc_23581 : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have h_loc_21321 : E.coordinate_extension_condition (fun _ : Unit => E.add_residue_representatives F.X (F.sequence_index_bound j)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv ((arithmetic_indices_spec F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := h_loc_7541 E (AffineRelationSystem.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.add_residue_representatives F.X (F.sequence_index_bound j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω))
    (F.ExtendedAuxiliaryPolynomialBounds w) hcard h_loc_17113 hlo_128 (fun _ => h_loc_15316 F.c (by simp) F.q (by simp)) (fun _ => h_arg_10190)
    (fun _ => h_le_8100 F.q (by simp)) h_loc_21321 h_loc_13789 (fun _ => h_arg_2944) h_le_8740 h_loc_6445 (NumberFieldProbability.auxiliary_bound_omit_coordinate E F w j h_loc_4901)
  have hsum : E.residue_family_element (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.add_residue_representatives F.X (F.sequence_index_bound j)) = F.arithmetic_analytic_parametrization_base_change j := by
    simp only [residue_family_element, Finset.univ_unique, finset_sum_character_singleton, ArithmeticMeasureIndices.arithmetic_analytic_parametrization_base_change]
  rw [hsum] at key
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
