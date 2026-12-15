import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace is_nonzero_mod_prime

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def parameter_matrix (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem binary_residue_family_eq_matrix_sum (Z X : characteristic_locus → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    binary_residue_family Z X z = fun α ω => ∑ β, ((parameter_matrix (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * binary_residue_family Z X 0 β ω := by
  funext α ω
  cases α <;> simp [binary_residue_family, parameter_matrix]
  ring

omit [Fact p.Prime] in
theorem uniformization_reindex {Z X : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω b => binary_residue_family Z X 0 b ω) (z : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω b => binary_residue_family Z X z b ω :=
  h.siegel_uniformization_of_ker_eq fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, binary_residue_family, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem lifted_basis_of_coeff_zero {w : Matrix Unit Bool (witt_vector_ring p)} (h : (w () false).coeff 0 ≠ 0) : IntegralDifferentialBasis w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem lifted_field_basis_of_witt (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) :=
  lifted_basis_of_coeff_zero (by simp [residue_basis_matrix])

omit [NeZero p] in
theorem residue_basis_matrix_add_cast (r : ℤ) (s : witt_vector_ring p) :
    residue_basis_matrix s * (parameter_matrix r).map (Int.cast : ℤ → witt_vector_ring p) = residue_basis_matrix ((r : witt_vector_ring p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, residue_basis_matrix, parameter_matrix]
  ring

end is_nonzero_mod_prime

open is_nonzero_mod_prime in
theorem nonzero_mod_prime : is_nonzero_mod_prime := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_loc_12974 := uniformization_reindex hU z
  have pull : ∀ s, ξ (binary_residue_family Z X z) (residue_basis_matrix s) a = ξ (binary_residue_family Z X 0) (residue_basis_matrix ((z.val : witt_vector_ring p) + s)) a := by
    intro s
    have e := hF.pull (binary_residue_family Z X 0) (parameter_matrix (z.val : ℤ)) (residue_basis_matrix s) a hU
      (by rw [binary_residue_family_eq_matrix_sum Z X z] at h_loc_12974; exact h_loc_12974) (lifted_field_basis_of_witt s)
    rw [← binary_residue_family_eq_matrix_sum, residue_basis_matrix_add_cast] at e
    simpa using e
  have hframe : IntegralDifferentialBasis (scale_witt_column false t (residue_basis_matrix (y - (z.val : witt_vector_ring p)))) :=
    lifted_basis_of_coeff_zero (by simp [scale_witt_column, residue_basis_matrix])
  have e1 : ξ (binary_residue_family Z X 0) (residue_basis_matrix y) a = ξ (binary_residue_family Z X z) (residue_basis_matrix (y - (z.val : witt_vector_ring p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (binary_residue_family Z X 0) (residue_basis_matrix ((z.val : witt_vector_ring p) + WittVector.teichmuller p ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) *
      (y - (z.val : witt_vector_ring p)))) a = ξ (binary_residue_family Z X z) (scale_witt_column false t (residue_basis_matrix (y - (z.val : witt_vector_ring p)))) a := by
    rw [← pull, ← hF.unit (binary_residue_family Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p)) h_loc_12974 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [scale_witt_column, residue_basis_matrix, ← mul_assoc, ← map_mul]
    · simp [scale_witt_column, residue_basis_matrix]
  have h := (hL z).2 _ a t (lifted_field_basis_of_witt (y - (z.val : witt_vector_ring p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end w_arith.AllDegreesForm_1.ExactFibreBounds
