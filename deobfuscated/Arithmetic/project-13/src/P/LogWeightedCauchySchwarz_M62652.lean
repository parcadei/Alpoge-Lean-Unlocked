import P.PrimeConditionOverNumberFields_M35333

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

def prime_indexed_map_preserves_inf : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') =
      A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ A.B.disjoint_average_norm_dist_bounds ℓ U'

def number_field_measure_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    (∀ ℓ : Nat.Primes, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_local_discrepancy ℓ U U'

def number_field_prime_condition_71 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.GeneratedSublattice U →
      A.GeneratedSublattice U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' ≤ A.B.prime_local_pairing q U U'

def has_finite_prime_support : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_submodule_distance ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        Con_101.rel U U'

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

def prime_degree_reduction : Prop := is_unramified_prime → is_ramified_prime → has_good_reduction_1 → measure_prime_ideal_bound → number_field_prime_condition_71 →
    number_field_prime_hypothesis_2

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open w_arith.AllDegreesForm_1.EquivariantRadialContraction

theorem prime_condition_of_finite_support (assemble : local_prime_bounds) (le : has_finite_prime_support) (valuation_implication : measure_prime_ideal_bound) :
    prime_pair_weight_bound_1 :=
  assemble le valuation_implication

theorem prime_hypothesis_of_good_reduction (assemble : prime_degree_reduction) (prime_natural_bound_1 : prime_indexed_map_preserves_inf) (summable : number_field_measure_hypothesis)
    (h_arg_7079 : number_field_measure_hypothesis → number_field_prime_condition_71) (sup : number_field_measure_hypothesis → is_unramified_prime)
    (inf : prime_indexed_map_preserves_inf → number_field_measure_hypothesis → is_ramified_prime) (lower : number_field_measure_hypothesis → has_good_reduction_1)
    (valuation_implication : measure_prime_ideal_bound) :
    number_field_prime_hypothesis_2 :=
  assemble (sup summable) (inf prime_natural_bound_1 summable) (lower summable) valuation_implication (h_arg_7079 summable)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem prime_natural_bound_1 : prime_indexed_map_preserves_inf := by
  intro A ℓ U U'
  have h := A.B.local_lattice_map_eq_inf ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : cast_int_matrix A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [int_102.Sub.comap_valuation_eq_one_iff_3] using h

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace prime_degree_reduction

theorem log_weighted_cauchy_schwarz (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end prime_degree_reduction

open prime_degree_reduction in
theorem reduce_prime_degree : prime_degree_reduction := by
  intro sup inf lower valuation_implication h_arg_7079 A q a U U' V ha hU hU'
  classical
  set s := (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_arg_7079 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.prime_pair_weight_2 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a W W' :=
      fun W W' => by
    simp only [PrimeLocalModels.prime_pair_weight_2, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_weighted_cauchy_schwarz s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_weighted_cauchy_schwarz s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_loc_13610 := (valuation_implication A.F q a ha).2
    have key : prime_integral_weight q a * Con_101.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      rw [h_loc_13610, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end
