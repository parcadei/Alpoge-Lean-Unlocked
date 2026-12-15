import P.SingletonHeightBoundIff_M47935
import P.ExistsThresholdForLogBound_M45441
import P.ScaleRadiusOneIff_M73340
import P.EventuallyPrimeBound_M62650
import P.OneLeHeight_M51952
import P.MapLeOfEntrywiseLe_M90125
import P.DisjointAverageNormDistBounds_M28661
import P.RepresentsUltralimitScalarAction_M84128

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

def projective_residue_value (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.local_subspace_mass q T n

def prime_local_weight_1 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def prime_local_pairing (A : DenseRationalPlaceSystem) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  ArithmeticHypotheses.subspace_pair_measure A U U' - Real.log q * A.prime_local_discrepancy q U U'

def conjugate_point_condition {k : ℕ} (E : IntegralUnimodularTuple A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.exi_113 (0, 1)) + 186 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

abbrev exists_bounded_metric_extension (A : DenseRationalPlaceSystem) (g : configuration_permutation_subgroup prime_measure_index) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def permutation_support_condition (I : Finset prime_measure_index) (g : configuration_permutation_subgroup prime_measure_index) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure ApproximateInvariantBounds (A : DenseRationalPlaceSystem) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) (ThetaAdditionLaw : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y ThetaAdditionLaw → weighted_atlas_transform.is_bounded_integral_filtration z ThetaAdditionLaw → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, permutation_support_condition I g → A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ThetaAdditionLaw → Φ y - a' * isi_100 y.exists_maximal_ideal_of_valuation ≤ Φ (A.toNormalizedMeasureAction.aeval_preserves_congruence g y)
  le : ∀ y, A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ThetaAdditionLaw → Φ y ≤ a * isi_100 y.exists_maximal_ideal_of_valuation

end w_arith.E.BlockNormalForm
