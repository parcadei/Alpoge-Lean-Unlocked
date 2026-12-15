import Mathlib.RingTheory.PowerBasis
import P.Eval2PderivSumSmulMap_M87860

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def distance_sq_extrapolation_bound : GradedCoefficientSystem f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extrapolation_mul_apply (x y : GradedCoefficientSystem f) (i : Fin (s + 1)) :
    distance_sq_extrapolation_bound (x * y) i = ∑ k, x.1 i k * distance_sq_extrapolation_bound y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem extrapolation_pow_eq_single : ∀ (n : ℕ) (h : n < s + 1), distance_sq_extrapolation_bound (coordinate_derivative_of_simple_root f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', extrapolation_mul_apply, extrapolation_pow_eq_single n (by omega)]
    simp [Pi.single_apply, coordinate_derivative_of_simple_root, rational_extension_matrix, ne, Fin.ext_iff (a := i)]

private theorem extrapolation_mul_pow_apply (x : GradedCoefficientSystem f) (i j : Fin (s + 1)) :
    distance_sq_extrapolation_bound (x * coordinate_derivative_of_simple_root f ^ j.1) i = x.1 i j := by
  rw [extrapolation_mul_apply, extrapolation_pow_eq_single _ j.2]
  simp [Pi.single_apply]

private theorem extrapolation_injective : Function.Injective (distance_sq_extrapolation_bound (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← extrapolation_mul_pow_apply, ← extrapolation_mul_pow_apply, mul_comm x, mul_comm y, extrapolation_mul_apply, extrapolation_mul_apply, h])

private theorem extrapolation_sum_smul_pow (v : Fin (s + 1) → ℚ) : distance_sq_extrapolation_bound (∑ i, v i • coordinate_derivative_of_simple_root f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, extrapolation_pow_eq_single _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def exists_integer_basis_of_coeff_bound : Module.Basis (Fin (s + 1)) ℚ (GradedCoefficientSystem f) :=
  .ofEquivFun (.ofBijective distance_sq_extrapolation_bound ⟨extrapolation_injective, fun v => ⟨_, extrapolation_sum_smul_pow v⟩⟩)

private theorem basis_repr_eq_coordinate (x : GradedCoefficientSystem f) (i : Fin (s + 1)) : exists_integer_basis_of_coeff_bound.repr x i = distance_sq_extrapolation_bound x i := rfl

private theorem basis_eq_outside_exceptional_set (i : Fin (s + 1)) : exists_integer_basis_of_coeff_bound i = coordinate_derivative_of_simple_root f ^ i.1 :=
  extrapolation_injective (funext fun j => by
    rw [← basis_repr_eq_coordinate, Module.Basis.repr_self, extrapolation_pow_eq_single _ i.2, Finsupp.single_eq_pi_single])

private theorem generator_power_coordinate (i : Fin (s + 1)) : distance_sq_extrapolation_bound (coordinate_derivative_of_simple_root f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (extrapolation_mul_pow_apply (coordinate_derivative_of_simple_root f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem root_pow_of_dvd : coordinate_derivative_of_simple_root f ^ (s + 1) = ∑ i, f i • coordinate_derivative_of_simple_root f ^ i.1 := by
  refine (extrapolation_injective ((funext generator_power_coordinate).trans (extrapolation_sum_smul_pow fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem split_lie_equations_zero (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • coordinate_derivative_of_simple_root f ^ i.1 : GradedCoefficientSystem f).1 j 0 = v j :=
  congrFun (extrapolation_sum_smul_pow v) j

theorem specialization_action_eq_self (x : GradedCoefficientSystem f) : equivariant_period_action (coordinate_derivative_of_simple_root f) x = x :=
  extrapolation_injective (extrapolation_sum_smul_pow _)

theorem exists_algebra_hom_on_generated_subalgebra {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : GradedCoefficientSystem f →ₐ[ℚ] A, ψ (coordinate_derivative_of_simple_root f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (GradedCoefficientSystem f) := ⟨coordinate_derivative_of_simple_root f, s + 1, exists_integer_basis_of_coeff_bound, basis_eq_outside_exceptional_set⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← generator_power_coordinate]
    rfl
  have gen : powers.lift r zero (coordinate_derivative_of_simple_root f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← specialization_action_eq_self x, equivariant_period_action]
  simp only [map_sum, map_smul, map_pow, gen]

theorem exists_filtered_section_pair : ∃ b : Module.Basis (Fin (s + 1)) ℚ (GradedCoefficientSystem f), (∀ i, b i = coordinate_derivative_of_simple_root f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨exists_integer_basis_of_coeff_bound, basis_eq_outside_exceptional_set, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basis_repr_eq_coordinate, basis_eq_outside_exceptional_set, extrapolation_mul_pow_apply]⟩

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
