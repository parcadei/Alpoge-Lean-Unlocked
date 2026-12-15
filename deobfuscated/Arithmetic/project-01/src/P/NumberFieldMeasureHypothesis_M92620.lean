import P.PrimePairWeightBound_M62008

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

def prime_indexed_map_preserves_inf : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') = A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ A.B.disjoint_average_norm_dist_bounds ℓ U'

def number_field_measure_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    (∀ ℓ : Nat.Primes, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_local_discrepancy ℓ U U'

def number_field_prime_condition_71 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.GeneratedSublattice U → A.GeneratedSublattice U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' ≤ A.B.prime_local_pairing q U U'

def has_finite_prime_support : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_submodule_distance ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * Con_101.rel U U'

def is_unramified_prime : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (U U' V : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.B.prime_submodule_distance ℓ a (U ⊔ U') V ≤ A.B.prime_submodule_distance ℓ a U V + A.B.prime_submodule_distance ℓ a U' V + A.B.prime_local_discrepancy ℓ U U'

def is_ramified_prime : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (U U' V : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.B.prime_submodule_distance ℓ a V (U ⊓ U') ≤ A.B.prime_submodule_distance ℓ a V U + A.B.prime_submodule_distance ℓ a V U' + A.B.prime_local_discrepancy ℓ U U'

def has_good_reduction_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * Con_101.rel U U' ≤
      A.B.prime_submodule_distance ℓ a U U' + A.B.prime_local_discrepancy ℓ U U'

def measure_prime_ideal_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    log_residue_norm a = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    prime_integral_weight q a = ∑ ℓ ∈ (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def local_prime_bounds : Prop := has_finite_prime_support → measure_prime_ideal_bound → prime_pair_weight_bound_1

def prime_degree_reduction : Prop := is_unramified_prime → is_ramified_prime → has_good_reduction_1 → measure_prime_ideal_bound → number_field_prime_condition_71 → number_field_prime_hypothesis_2

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
