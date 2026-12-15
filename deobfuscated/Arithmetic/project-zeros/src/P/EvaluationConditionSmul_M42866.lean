module

public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.ArithmeticIndexEqAdd_M67846
public import P.OneLeUltrascaleHeight_M69196
public import P.UniformCoordinatesAndExtension_M77035
public import P.RelativeDifferentialAnnulusBound_M79987
public import P.BoundedWeightedFamilyEstimate_M20949

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureIndices

variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

open Classical in
def polynomial_bounds_of_measure_indices : PolynomialListBounds L := fun τ' j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def indexed_polynomial_bounds : PolynomialListBounds L := galois_polynomial_bounds F.τ F.i F.f + galois_polynomial_bounds F.V.1 F.V.2 F.r

theorem int_cast_scale_factorization : F.s = E.exists_multiple_of_eigenvalue_mem F.indexed_polynomial_bounds := rfl

def measure_index_size (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance measure_index_size_ne_zero (i : Option (Fin F.M)) : NeZero (F.measure_index_size i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def indexed_characteristic_locus : ∀ i : Option (Fin F.M), characteristic_locus → mem_of_coordinate_extension E.w.D (F.measure_index_size i)
  | none => F.X
  | some k => F.sequence_index_bound k

end ArithmeticMeasureIndices

theorem exists_uniform_differential_point_bound_1 : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (∀ a ∈ [F.y, F.s, F.exists_rational_intertwiner_of_weight_vanishing, F.residue_factors_through_zmod, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.EncodingSizeBounds F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.RelativeDifferentialPointData F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  NumberFieldMeasure_6.ArchimedeanMeasure_2.exists_arithmetic_measure_indices

theorem evaluation_condition_smul {E : BlowupSequenceOpenCover L} {m : ℕ} {a : galois_weight_type L} (h : galois_weight_type.power_series_evaluation_condition E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    galois_weight_type.power_series_evaluation_condition E.g m (t • a) :=
  NumberFieldMeasure_6.ArchimedeanMeasure_2.evaluation_condition_smul_1 h ht

theorem arithmetic_indices_spec {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) :
    siegel_uniformization_1 F.X ∧ E.coordinate_extension_condition F.sequence_index_bound ∧ (∀ k, siegel_uniformization_1 (E.add_residue_representatives F.X (F.sequence_index_bound k))) ∧ E.coordinate_extension_condition F.indexed_characteristic_locus :=
  NumberFieldMeasure_6.OptionalRootIndices.uniform_coordinates_and_extension F

theorem residue_factorization_eq_sum {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.exists_rational_intertwiner_of_weight_vanishing τ j μ ≤ F.s τ j μ) ∧ F.residue_factors_through_zmod = F.exists_rational_intertwiner_of_weight_vanishing + F.c :=
  NumberFieldMeasure_6.NormalizedLocalMeasure.order F

theorem conjugate_index_bounds : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (∀ τ j μ, F.c τ j μ ≤ E.exists_multiple_of_eigenvalue_mem F.polynomial_bounds_of_measure_indices τ j μ) ∧ E.compatible_polynomial_bounds F.indexed_polynomial_bounds F.polynomial_bounds_of_measure_indices ∧
      (∀ V, E.conjugate_index_1 F.indexed_polynomial_bounds V ≤ 2 * F.r) ∧ (∀ V, E.conjugate_index_1 F.polynomial_bounds_of_measure_indices V ≤ 2 * F.r) ∧
      ((E.lie_word_functional_of_graph_condition F.indexed_polynomial_bounds + E.lie_word_functional_of_graph_condition F.polynomial_bounds_of_measure_indices : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.indexed_polynomial_bounds τ j ≤ F.m) ∧
      ∀ τ j, F.polynomial_bounds_of_measure_indices τ j ≤ F.m :=
  NumberFieldMeasure_6.WittRootEstimates.fiber_count_rigidity

theorem integral_base_change_identity : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, ∀ j, isi_100 (F.arithmetic_analytic_parametrization_base_change j) = F.common_zero_iff_of_span_eq :=
  NumberFieldMeasure_6.OptionalRootIndices.base_change_common_norm

theorem exists_auxiliary_polynomial_with_height_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.ultrafilter_bounded (F.ExtendedAuxiliaryPolynomialBounds w) ∧ (F.ExtendedAuxiliaryPolynomialBounds w).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F.ExtendedAuxiliaryPolynomialBounds w) ≤ E.Z ^ (κ + 1) :=
  NumberFieldMeasure_6.ArithmeticMetricNullity.bounded_weighted_family_estimate

theorem galois_weight_bounds (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  NumberFieldMeasure_6.WittRootEstimates.relative_differential_annulus_bound hH

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
