import P.TransferInvariantValuationPredicate_M88588
import P.ExistsUniformTraceBound_M45159

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev InvolutionPreservingRepresentation (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def definable_coordinate_bounds {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def map_mod_principal (S : Matrix (Fin r) (Fin r) ℚ) (m : InvolutionPreservingRepresentation r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def OrthogonalMatrixSplitting (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def bounded_lift_relation (𝔲 : Sub r) (X : ℝ) (T T' : WittCoordinateLift (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  is_admissible_matrix.SmallRangeSequence 𝔮 (polynomial_sum_bound T T') ∧ PolynomialExpressionBound 𝔮 N ∧
    ∀ T₀ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, ∀ T'' ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔮 (polynomial_sum_bound T₀ T'') → T'' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T') T'
def bounded_period_condition (𝔲 : Sub r) (B : ℕ) (T : WittCoordinateLift (g + r)) : Prop := ∃ 𝔫, is_admissible_matrix.lie_subspace_compatible 𝔫 T ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T ∧
  ¬ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ∧ PolynomialExpressionBound 𝔫 B
def Gal_100 (M : ℕ) (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : InvolutionPreservingRepresentation r → ℤ) (c : Option (InvolutionPreservingRepresentation r) → FiniteRelationWitnesses g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * map_mod_principal S m = 0) ∧
    (∀ o c', O.valuation (is_admissible_matrix.co M T (o, c')) ≤ O.valuation (is_admissible_matrix.co M T (o, c o))) ∧
    O.valuation (∏ m, (is_admissible_matrix.co M T (some m, c (some m)) / is_admissible_matrix.co M T (none, c none)) ^ χ m) ≠ 1
def NormalizedWeightCoordinates (M : ℕ) (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) : Prop := ∃ (s : Finset (InvolutionPreservingRepresentation r)) (c : Option (InvolutionPreservingRepresentation r) → FiniteRelationWitnesses g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => map_mod_principal S.1 m.1) ∧ is_admissible_matrix.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, is_admissible_matrix.co M T (some m, c (some m)) = is_admissible_matrix.co M T (none, c none)
def witt_lift_set_point_condition (𝔲 : Sub r) (V : Set (WittCoordinateLift (g + r))) (p : WittCoordinateLift (g + r)) : Prop := ∀ T : ℂ → WittCoordinateLift (g + r), witt_curve_condition_1 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → complex_family_growth 1 (exists_uniform_residue_bound T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p
def TorusCoordinateRealization (M : ℕ) (T : WittCoordinateLift (g + r)) (k : Equ_100) (y : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k) : Prop :=
  T ∈ theta_coordinate_value_pow_four_transform g r ∧ dou_100 M ∈ k ∧ ∀ i, (y i : ℂ) = definable_coordinate_bounds (is_admissible_matrix.co M T) i

def normalized_weight_valuation_condition : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, NormalizedWeightCoordinates M 𝔲 T ∧
  ∀ k : Equ_100, dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ p) i ∈ k) → F.complex_polynomial_ideal_degree_condition k.toSubfield c (is_admissible_matrix.co M T)
def height_bound_of_differential_height_data : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ (E : Equ_100) [NumberField E] V, F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : Equ_100) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → dou_100 M ∈ k →
    (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) → TorusCoordinateRealization M T k₁ y → NormalizedWeightCoordinates M 𝔲 T → witt_lift_set_point_condition 𝔲 V T → DifferentialHeightData k (Gal_100 M 𝔲 T) t →
      ht y ≤ C * (field_height_constant k + t + Module.finrank ℚ k)
def valuation_pair_condition_2 (g r M : ℕ) (P : WittCoordinateLift (g + r) → WittCoordinateLift (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', OrthogonalMatrixSplitting 𝔲 →
    TorusCoordinateRealization M T k y → TorusCoordinateRealization M T' k y' →
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ bounded_lift_relation 𝔲 (A ^ c) T T') ∧
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ P T T' O ∧
      (T' ∉ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) ∨ Gal_100 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ bounded_period_condition 𝔲 B T')
def infinite_place_bound_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, valuation_pair_condition_2 g r M fun _ _ _ => True
def number_field_place_bound_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), is_admissible_matrix.SmallRangeSequence 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ is_admissible_matrix.subobject_of_weighted_submodule T) ∧ PolynomialExpressionBound 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def weight_valuation_condition_2 : Prop := IntegralMatrixHypotheses fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ E) V → (∀ y ∈ E, σ y = y) → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ p p' →
    D.theta_locus_at V p' → D.theta_locus_at V p
def number_field_valuation_condition_93 : Prop :=
  unlikely_intersection_height_bound_2 → matrix_submodule_condition_5 → invariant_valuation_matrix_submodule_condition → integral_matrix_spec_and_dimension_formula → valuation_transfer_matrix_submodule_condition → matrix_submodule_compatibility → weight_valuation_condition_2 → normalized_weight_valuation_condition → eliminant_differential_continuity_condition → height_bound_of_differential_height_data → infinite_place_bound_1 → number_field_place_bound_2 → is_admissible_matrix.polynomial_list_admissible box_parametrization_principle

def witt_lift_valuation_level_condition (M : ℕ) (T : WittCoordinateLift (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : power_series_order_ideal g → ℤ, ∃ c : FiniteRelationWitnesses g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (is_admissible_matrix.co M T (none, c')) ≤ O.valuation (is_admissible_matrix.co M T (none, c))
def valuation_level_without_equivariant_orbit : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, valuation_pair_condition_2 g r M fun _ T' O => witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O
def maximal_valuation_coordinate_selection : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, valuation_pair_condition_2 g r M fun _ T' O => witt_lift_valuation_level_condition M T' O

end is_admissible_matrix.galois_equivariant_correspondence_growth
