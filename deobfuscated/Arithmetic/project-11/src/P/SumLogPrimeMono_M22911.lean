import P.LocalPairWeight_M99433
import P.CompactChartDensityGluing_M24585

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.PrimeIndexedFamilies
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

theorem prime_factor_log_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_log_prime_mono {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorization_mul_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem local_pair_weight_log_bound : prime_set_condition_3 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [prime_factor_log_sum]
  exact sum_log_prime_mono fun ℓ =>
    FinitePrimeBounds_1.subspace_pair_weight_le ℓ (factorization_mul_nonneg hφ ℓ) U U'

theorem prime_support_criterion : prime_counting_condition_1 := by
  intro A m φ U U' h_arg_1029 hφ
  simp only [local_pair_weight_1, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_prime_mono fun ℓ =>
    FinitePrimeBounds_1.subspace_pair_weight_triangle ℓ (factorization_mul_nonneg hφ ℓ) U U' h_arg_1029

end ExplicitBounds_1.PrimeIndexedFamilies
