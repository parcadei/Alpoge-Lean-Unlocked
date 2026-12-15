import P.EventuallyAvoidSmallDivisors_M74735
import P.CoprimeSumHypotheses_M25581
import P.EvalAppendRenameRight_M50171
import P.CoprimeSumHypotheses_M59837
import P.EventuallyAvoidSmallDivisors_M86183
import P.ResidueDerivationData_M13863
import P.ExistsThresholdForLogBound_M45441

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
structure _root_.w_arith.Pri_100.ResidueDerivationData (d : SubspaceDegree A) {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : characteristic_locus → ℤ
  Y : characteristic_locus → ℤ
  location : Loc X
  local_data : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  left_is_rat : IsRat d y₁ ((w_arith.Pri_100.hom_200 s) + 1) D₁
  right_is_rat : IsRat d y₂ ((w_arith.Pri_100.hom_200 s) + 1) D₂
  iterate_upper_bound_add : w_arith.Pri_100.CompatibleReductionLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.EquivariantPeriodMap j α) X
  lift₂ : w_arith.Pri_100.CompatibleReductionLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → residue_coordinate_space
  E₁ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  eventually_norm_sub_fderiv_le_second_variable : ∀ p, siegel_uniformization_1 (exi_114 (E₁ p) (E₂ p))
  hat : ∀ p v, prime_power_residue_family_condition s (homogeneous_gluing_base_change (E₁ p) (E₂ p) (prime_ideal_extension_step k v)) (prime_power_lift_condition_reindex (g v) X) ∧ prime_power_residue_family_condition s (E₂ p) (prime_power_lift_condition_reindex (g v) Y)
abbrev _root_.w_arith.Pri_100.ResidueDerivationData.x {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : TupleClosureAxioms C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := scaled_pair_sum (𝒮 p).T j α (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) (prime_ideal_extension_step k v)) (U.E₂ p)
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
