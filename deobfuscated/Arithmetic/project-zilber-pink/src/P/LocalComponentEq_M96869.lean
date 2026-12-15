module
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.MetricCone

variable {A : DenseRationalPlaceSystem}

def local_divisor_spaces_1 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : DenseRationalPlaceSystem.LocalDivisorSpaces A where
  supp := Ps
  n := fun P => (A.pl P).exists_fixed_tripotent_of_idempotent (if P ∈ Ps then x P else 0)
  compact_chart_density_gluing := fun P => ((A.pl P).filtration_projection_properties _ 0).2.1

theorem local_divisor_spaces_support (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (local_divisor_spaces_1 Ps x).supp = Ps := rfl

theorem local_component_eq {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (local_divisor_spaces_1 Ps x).n P = (A.pl P).exists_fixed_tripotent_of_idempotent (x P) := by
  simp [local_divisor_spaces_1, hP]

theorem local_divisor_measure_le {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, isi_100 (x P).exists_maximal_ideal_of_valuation ≤ M P) : local_divisor_measure (local_divisor_spaces_1 Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold local_divisor_measure
  rw [local_divisor_spaces_support]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [local_component_eq x hP, (A.pl P).dist_basepoint_eq_filtration_value]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end com_125
