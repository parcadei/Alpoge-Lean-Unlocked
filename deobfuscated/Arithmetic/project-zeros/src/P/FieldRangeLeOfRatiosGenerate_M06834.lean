module

public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.ExistsFiniteFiberOffExceptionalSet_M96835

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

def gal_200 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure IntegralNodeData (A : DenseRationalPlaceSystem) (k : ℕ) where
  E : IntegralUnimodularTuple A k
  node : Fin k → ℤ
  inj : Function.Injective node
  node_value_eq : ∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)
  local_pair_relation : ℕ
  one_le_pair_relation : 1 ≤ local_pair_relation
  r_eq_of_denominator_ne_zero : ∀ v, E.R v = local_pair_relation
  two_le : 2 ≤ k

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def field_range_le_of_ratios_generate (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def indexed_int_polynomial (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def prime_polynomial : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def scaled_ball_mean_le_integral (v : Fin k) : ℤ := (F.indexed_int_polynomial v).eval (F.node v)

def CompatibleLieEmbedding (v : Fin k) : ℝ := Real.log |(F.scaled_ball_mean_le_integral v : ℝ)|

def padic_order_mul_log_prime (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.scaled_ball_mean_le_integral v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k) := int_102.Sub.wei_100 fun v => exists_common_integral_basis (F.E.z v) F.local_pair_relation

def lie_coordinate_transform : Matrix (Fin (k * (2 * F.local_pair_relation))) (Fin (2 * F.local_pair_relation) × Fin k) ℤ :=
  Matrix.of fun n transform_germ_unique => ((Polynomial.X - Polynomial.C (F.node transform_germ_unique.2)) ^ (transform_germ_unique.1 : ℕ) * F.indexed_int_polynomial transform_germ_unique.2 ^ (2 * F.local_pair_relation)).coeff n

def monodromy_comparison_condition : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, matrix_family_bilinear_form (F.E.z v) (F.E.exi_107.exi_113 ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.exi_107.polynomial_measure_constant F.E.exi_107 + 1 / 2 * ∑ v, isi_100 (F.E.z v) ^ 2

def bounded_complexity_polynomial_locus (v : Fin k) : A.M.F := (F.E.z v).represents_ultralimit_scalar_action F.local_pair_relation

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
