module

public import P.ScaledCoordinateMeasure_M95856
public import P.MulVolumeBallLeLintegralOfCircleAverag_M79399
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_joint_uniform_sequence {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : characteristic_locus → mem_of_coordinate_extension D q) (hX : siegel_uniformization_1 X) (M : ℕ) :
    ∃ sequence_index_bound : Fin M → characteristic_locus → mem_of_coordinate_extension D q₁, siegel_uniformization_1 fun ω => (X ω, fun k => sequence_index_bound k ω) := by
  obtain ⟨E, hE, hind⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (Fin M → mem_of_coordinate_extension D q₁) hX.1
  exact ⟨fun k ω => E ω k, Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : BlowupSequenceOpenCover L)

instance nonempty_configuration_space : Nonempty E.S.X := ⟨E.S.exists_fixed_tripotent_of_idempotent 0⟩

def field_to_space (u : E.w.W.M.F) : E.S.X := E.S.exists_fixed_tripotent_of_idempotent (E.A • u)

structure ArithmeticMeasureIndices where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : characteristic_locus → mem_of_coordinate_extension E.w.D q
  sequence_index_bound : Fin M → characteristic_locus → mem_of_coordinate_extension E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  one_le_cast_add_one : 1 ≤ M
  one_le_m : 1 ≤ m
  r_le : r ≤ m
  m_le_z : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  scale_witness : Antitone σ
  sigma_le_beta_mul_z : ∀ j, σ j ≤ E.A
  finite_matrix_identity_3 : ∀ j, r ≤ j → σ j = 0
  gap_eq_zero_or_ge : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  gap_le : ∀ j, σ j - σ (j + 1) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁)
  relfinrank_and_pow_lt_char : i + E.m₁ < E.preserves_product_and_polynomial
  valuation_eval_le_one : f ≤ r
  adm : SmallRangeSequence E.w E.sc m q
  side : E.arithmetic_parameter_condition_1 m (2 * r) q
  conjugate_diagonal_quadratic_le : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => (X ω, fun k => sequence_index_bound k ω)

namespace ArithmeticMeasureIndices

attribute [instance] ArithmeticMeasureIndices.hq ArithmeticMeasureIndices.hq₁

variable {E} (F : E.ArithmeticMeasureIndices)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.galois_index_step (F.τ, F.i)

def y : galois_weight_type L := E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds F.τ F.i F.f)

def s : galois_weight_type L := E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds F.τ F.i F.f + galois_polynomial_bounds F.V.1 F.V.2 F.r)

def exists_rational_intertwiner_of_weight_vanishing : galois_weight_type L := E.frame_vanishing_and_independence (E.weighted_prime_data F.σ F.r F.V)

def residue_factors_through_zmod : galois_weight_type L := E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => F.σ) F.r)

def c : galois_weight_type L :=
  E.frame_vanishing_and_independence fun τ' j k => if (τ', j) = F.V then 0 else E.prime_data_of_galois_weights (fun _ => F.σ) F.r τ' j k

def distinguished_field_element_1 : E.w.W.M.F := E.ℛ.pow_100 F.y F.q F.X

def distinguished_filtration : E.w.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)

def Y : E.w.W.M.F := F.distinguished_field_element_1 ⊞₂ F.distinguished_filtration

def p : E.w.W.M.F := E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)

def arithmetic_analytic_parametrization_base_change (k : Fin F.M) : E.w.W.M.F := E.ℛ.pow_100 F.c F.q (E.add_residue_representatives F.X (F.sequence_index_bound k))

def C : E.w.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ F.arithmetic_analytic_parametrization_base_change

def FilteredCoefficientConditions : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def common_zero_iff_of_span_eq : ℝ := isi_100 (E.ℛ.pow_100 F.c F.q F.X)

def measure_scale_1 : ℝ := F.common_zero_iff_of_span_eq ^ 2 * (1 - (F.M : ℝ)⁻¹)

def exp_ad_of_small_fixed_vector (k : Fin F.M) : E.S.X := E.field_to_space (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change k)

def x' : E.S.X := E.field_to_space (F.p ⊞₂ F.FilteredCoefficientConditions)

def disjoint_average_norm_dist_bounds : E.S.X := Local_1.FiniteNonnegativeSum.mul_volume_ball_le_lintegral_of_circle_average Finset.univ F.exp_ad_of_small_fixed_vector

end ArithmeticMeasureIndices

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
