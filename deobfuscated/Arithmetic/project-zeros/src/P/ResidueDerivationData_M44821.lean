module

public import P.FinsuppDualCoordinateRelation_M98069
public import P.Finset_NNReal_M86188

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def local_field_ball (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | admissible_field_set z ∧ filtration_condition_1 z ∧ isi_100 z ≤ r' ∧ ∃ I : Finset prime_measure_index, uniform_number_field_property_2 I ∧ supported_on_variables I z}

structure ResidueDerivationData (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  galois_coordinate_eq : ι → h.W.M.F × h.W.M.F
  I₀ : Finset prime_measure_index
  support_condition : ∀ i, supported_on_variables I₀ (galois_coordinate_eq i).1 ∧ supported_on_variables I₀ (galois_coordinate_eq i).2
  θ : ℝ
  theta_pos_3 : 0 < θ
  mab_100 : ∀ i, o + dist (galois_coordinate_eq i).1 (ℓ i).1 ≤ θ ∧ o + dist (galois_coordinate_eq i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, isi_100 (galois_coordinate_eq i).1 ≤ ρ ∧ isi_100 (galois_coordinate_eq i).2 ≤ ρ
  s : RationalShadowApproximation h p
  Y : Finset h.W.M.F
  IntegralFieldRealization : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (sum_index_at h.toExt).φ (galois_coordinate_eq i).1 ∈ Y ∧ A • (sum_index_at h.toExt).φ (galois_coordinate_eq i).2 ∈ Y ∧
    ((sum_index_at h.toExt).φ (galois_coordinate_eq i).1, A • (sum_index_at h.toExt).φ (galois_coordinate_eq i).2) ∈ IntegralFieldRealization ∧
    ((sum_index_at h.toExt).φ (galois_coordinate_eq i).1, 0) ∈ IntegralFieldRealization
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  presentation_polynomials : filtration_pair_bound Y IntegralFieldRealization r
  adm : filtration_range_condition Y r' κ (local_field_ball h.toExt r')
  der_100 : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).UniformTestBounds (local_field_ball h.toExt r') Y IntegralFieldRealization e ε s.field_range_le_of_ratios_generate
  parameter_nonneg_4 : 0 ≤ κ
  linear_count_le_log_cube : e + 2 * κ ≤ 1
  prime_measure_estimate_pos : 0 < t
  le_of_maximal_lie_bound : t * (ρ + θ) ≤ r'
  le_auxiliary_bound : 1 ≤ A
  generated_subring_le : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end ExtendedRiemannHypothesis_1.Sub_100
