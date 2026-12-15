module

public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.OnePointFactorNeZero_M86677
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

def integral_transition_matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def integer_coefficient_matrix (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symmetric_power_matrix integral_transition_matrix e

theorem matrix_at_infty_1 (K : Type) [Field K] (q e : ℕ) :
    induced_rectangular_matrix (projective_point_matrix (OnePoint.infty : OnePoint K)) q e = cast_int_matrix K (integer_coefficient_matrix q e) := by
  have hmul : projective_point_matrix (OnePoint.infty : OnePoint K) * integral_transition_matrix.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projective_point_matrix, integral_transition_matrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (symmetric_power_matrix (projective_point_matrix (OnePoint.infty : OnePoint K)) e)⁻¹ =
      symmetric_power_matrix (integral_transition_matrix.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← symmetric_power_matrix_mul, hmul, symmetric_power_matrix_one]
  have trace_bound_of_entry_bounds : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold induced_rectangular_matrix integer_coefficient_matrix
  rw [hinv]
  show _ = (trunc ℤ q e * symmetric_power_matrix integral_transition_matrix e).map (Int.castRingHom K)
  rw [Matrix.map_mul, trace_bound_of_entry_bounds, map_symmetric_power_matrix]

variable (P : Nat.Primes)

theorem kronecker_mul_vec_injective : Function.Injective (kronecker_mul_vec_apply_1 P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (prime_field_alg_closure P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem maximal_ideal_point_injective : Function.Injective (exists_complex_point_of_maximal_ideal P) := fun _ _ h => kronecker_mul_vec_injective P (OnePoint.coe_injective h)

theorem finite_point_ne_infty (v : ZMod P) : exists_complex_point_of_maximal_ideal P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def exceptional_projective_points : Finset (OnePoint (prime_field_alg_closure P)) := insert OnePoint.infty (Finset.univ.image (exists_complex_point_of_maximal_ideal P))

theorem sum_projective_line {β : Type} [AddCommMonoid β] (f : OnePoint (prime_field_alg_closure P) → β) :
    ∑ s ∈ exceptional_projective_points P, f s = f OnePoint.infty + ∑ v : ZMod P, f (exists_complex_point_of_maximal_ideal P v) := by
  classical
  unfold exceptional_projective_points
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => maximal_ideal_point_injective P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => finite_point_ne_infty P v

theorem sum_equiv_fin_symm {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end com_125
