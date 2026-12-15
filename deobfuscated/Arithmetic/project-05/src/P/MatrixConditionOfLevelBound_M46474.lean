module
public import P.PolynomialFiberCharts_M91904

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialFiberCharts
variable (F : PolynomialFiberCharts ρ)

def matrix_condition_of_level_bound (n : ℕ) : Submodule k (MvPolynomial (Fin (r + 1)) k) where
  carrier := {q | ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
    aeval F.Φ p - q ∈ Ideal.span (Set.range ρ)}
  add_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p + p', hp.add hp', ?_⟩
    rw [map_add]
    convert (Ideal.span (Set.range ρ)).add_mem h h' using 1
    ring
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c q ⟨p, hp, h⟩
    refine ⟨c • p, (homogeneousSubmodule _ k n).smul_mem c hp, ?_⟩
    rw [map_smul, ← smul_sub, smul_eq_C_mul]
    exact (Ideal.span (Set.range ρ)).mul_mem_left _ h

theorem level_mul_le_add (a b : ℕ) : F.matrix_condition_of_level_bound a * F.matrix_condition_of_level_bound b ≤ F.matrix_condition_of_level_bound (a + b) := by
  rw [Submodule.mul_le]
  rintro q ⟨p, hp, h⟩ q' ⟨p', hp', h'⟩
  refine ⟨p * p', hp.mul hp', ?_⟩
  rw [map_mul]
  have : aeval F.Φ p * aeval F.Φ p' - q * q' =
      (aeval F.Φ p - q) * aeval F.Φ p' + q * (aeval F.Φ p' - q') := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')

theorem homogeneous_submodule_le_level_one : homogeneousSubmodule (Fin (r + 1)) k F.D ≤ F.matrix_condition_of_level_bound 1 := by
  intro q hq
  rw [mem_homogeneousSubmodule] at hq
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have exists_weighted_homogeneous_monic_relation : ν.degree = F.D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hν)
  obtain ⟨p, hp, h⟩ := F.integral_solution_of_inverse_matrices ν exists_weighted_homogeneous_monic_relation
  have hm : monomial ν (q.coeff ν) = q.coeff ν • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ ⟨p, hp, h⟩

theorem level_one_pow_le_level (n : ℕ) : F.matrix_condition_of_level_bound 1 ^ n ≤ F.matrix_condition_of_level_bound n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (F.level_mul_le_add n 1)

theorem exists_homogeneous_lift_mod_span (n : ℕ) {q : MvPolynomial (Fin (r + 1)) k}
    (hq : q.IsHomogeneous (n * F.D)) : ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
      aeval F.Φ p - q ∈ Ideal.span (Set.range ρ) := by
  have hle : homogeneousSubmodule (Fin (r + 1)) k (n * F.D) ≤ F.matrix_condition_of_level_bound n := by
    rw [← homogeneousSubmodule_one_pow, mul_comm, pow_mul, homogeneousSubmodule_one_pow]
    have ten_101 : ∀ m : ℕ, homogeneousSubmodule (Fin (r + 1)) k F.D ^ m ≤ F.matrix_condition_of_level_bound 1 ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul' ih F.homogeneous_submodule_le_level_one
    exact (ten_101 n).trans (F.level_one_pow_le_level n)
  exact hle hq

end PolynomialFiberCharts
end Corollaries_1.LogCotangent_1
