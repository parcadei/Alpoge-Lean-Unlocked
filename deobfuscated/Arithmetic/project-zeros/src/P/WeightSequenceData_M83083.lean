module

public import P.ScaledCoordinateMeasure_M95856
public import P.UniformizationOfBasisImages_M24480
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : BlowupSequenceOpenCover L)

def galois_weight_of_sequence (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : galois_weight_type L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.real_slice i).indicator 1 μ else 0

structure WeightSequenceData where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : PrimeSumParameters_1 L
  S : Local_1.ResidueConfigurations_1.rational_scale_bound
  X : Local_1.ResidueConfigurations_1.invariant_pair_family S E.w.D
  one_le_m : 1 ≤ m
  nat_abs_le_level_bound : m ≤ m'
  r_le : r ≤ m'
  index_le_scale : (m' : ℝ) ≤ E.Z
  index_le_scale_size : m' ≤ E.sc.n
  relfinrank_and_pow_lt_char : i < E.preserves_product_and_polynomial
  scale_witness : Antitone σ
  sigma_le_beta_mul_z : ∀ j, σ j ≤ E.g.β * E.Z
  finite_matrix_identity_3 : ∀ j, r ≤ j → σ j = 0
  coeff_eq_zero_of_ge : ∀ j, r ≤ j → α j = 0
  alpha_le_one : ∀ j, α j ≤ σ j
  step_eq_zero_or_bounded : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.measure_scale_2 i)
  exists_smul_translate_of_periodic : S.P = E.P
  upsilon_eq : S.υ = E.υ
  r_eq : S.r = r
  exists_uniform_encoding_bounds : E.EncodingSizeBounds m (E.frame_vanishing_and_independence v) (S.N 0)
  local_conditions : E.EncodingSizeBounds m (E.frame_vanishing_and_independence v) S.Ω
  adm : ∀ j ≤ r, SmallRangeSequence E.w E.sc m' (S.N j)
  small_range_sequence : SmallRangeSequence E.w E.sc m' S.nilpotent_period_map_det_norm_criterion
  side : ∀ j ≤ r, E.RelativeDifferentialPointData m r (S.N j)
  relative_differential_points : E.RelativeDifferentialPointData m r S.Ω
  root_submonoid_le : E.Υ * S.nilpotent_period_map_det_norm_criterion ≤ S.N r
  hundred_le_u_of_scale_separation : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.nilpotent_period_map_det_norm_criterion
  upsilon_mul_omega_le : E.Υ * S.Ω ≤ S.nilpotent_period_map_det_norm_criterion
  top_le : S.N 0 * E.Υ ≤ E.top
  omega_mul_upsilon_le_exp : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace WeightSequenceData

variable {E} (F : E.WeightSequenceData)

def B : E.w.W.M.F := E.ℛ.pow_100 (E.frame_vanishing_and_independence F.v) (F.S.N 0) (F.X.X 0)

def tensor_parameter_relations : E.w.W.M.F := E.ℛ.pow_100 (E.frame_vanishing_and_independence F.v) F.S.Ω F.X.indexed_characteristic_locus

def e (j : ℕ) : galois_weight_type L := E.galois_weight_of_sequence F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.arithmetic_measure_constant * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def weight_sequence_field_element : E.w.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (F.X.X' j)

def lagrange_numerator : E.w.W.M.F := E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus ⊞₂ (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V

end WeightSequenceData

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
