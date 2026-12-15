module

public import P.AdmissibleHeightParameters_M54509
import P.IntegralFactorOfCommutingTransform_M78307

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

namespace PrimeSupport_1

theorem sum_log_prime_factorization (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_log_block_bounds_le {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem mul_factorization_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end PrimeSupport_1

open PrimeSupport_1 in
theorem map_bilinear_expression : decode_assignment := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold subobject_comparison_value
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [sum_log_prime_factorization]
    unfold subobject_comparison_value
    exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.subspace_pair_weight_le ℓ (mul_factorization_nonneg hφ ℓ) U U'

open PrimeSupport_1 in
theorem e2 : double_block_equiv := by
  intro A m φ U U' h_arg_1029 hφ
  simp only [subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.subspace_pair_weight_triangle ℓ (mul_factorization_nonneg hφ ℓ) U U' h_arg_1029

end w_arith.E.ArithmeticHypotheses
