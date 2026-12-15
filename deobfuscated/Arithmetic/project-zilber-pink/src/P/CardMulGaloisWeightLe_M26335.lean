import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.SumExEqIteDvd_M71685
import P.NormFiniteCharacter_M01585
import P.GaloisWeightEqFiniteSum_M95318
import P.TwoLeAbsNormMaximalIdeal_M17456

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem norm_galois_character (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  norm_finite_character ψ σ

theorem galois_prime_sum_im_eq_zero (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (residue_triple_fiber_sum hr σ n).im = 0 :=
  galois_coefficient_im_eq_zero hr hab σ n

theorem galois_weight_le_real_part (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * galois_weight σ n ≤ (residue_triple_fiber_sum hr σ n).re :=
  galois_weight_le_coefficient hr hab σ n

theorem galois_weight_error_sum_le (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * galois_weight σ n) ≤
      2 * number_field_constant L * Real.log x :=
  galois_weight_sum_error_bound hr hab σ x hx

theorem galois_weight_nonneg (σ : Gal(L/K)) (n : ℕ) : 0 ≤ galois_weight σ n :=
  galois_weight_nonneg_1 σ n

theorem galois_weight_prime_1 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    galois_weight σ p = (galois_index_action σ p : ℝ) * Real.log p :=
  galois_weight_prime σ hp

theorem index_mul_log_le_galois_weight (σ : Gal(L/K)) (n : ℕ) :
    (galois_index_action σ n : ℝ) * Real.log n ≤ galois_weight σ n :=
  galois_index_mul_log_le_weight σ n

theorem card_mul_galois_weight_le (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * galois_weight σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  galois_card_mul_weight_le σ n

theorem frobenius_count_eq_sum (σ : Gal(L/K)) (x : ℝ) :
    (count_prime_ideals (frobenius_prime_set_1 σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (galois_index_action σ n : ℝ) :=
  count_frobenius_primes_eq_sum σ x

end

end is_admissible_shift
end Deduction_1
