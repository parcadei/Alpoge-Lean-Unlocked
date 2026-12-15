module
public import P.DistLeOfRareResidueError_M61427
public import P.MatrixFourierTransform_M19468

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace PrimeValuations.decode_assignment
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem dyadic_valuation_eq (X Y : residue_ring_mod_nat p) : zmod_two_by_two_matrix_pairing X Y = (X + Y).det - X.det - Y.det := by
  simp only [zmod_two_by_two_matrix_pairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem matrix_pairing_symmetric (X Y : residue_ring_mod_nat p) : zmod_two_by_two_matrix_pairing X Y = zmod_two_by_two_matrix_pairing Y X := by
  rw [dyadic_valuation_eq, dyadic_valuation_eq, add_comm]; ring

theorem trace_pair_decomposition (X X' Y : residue_ring_mod_nat p) : zmod_two_by_two_matrix_pairing (X + X') Y = zmod_two_by_two_matrix_pairing X Y + zmod_two_by_two_matrix_pairing X' Y := by
  simp [zmod_two_by_two_matrix_pairing, add_mul]

theorem tensor_subspace_condition_neg (U : Sub p) (X : residue_ring_mod_nat p) : tensor_subspace_condition U (-X) ↔ tensor_subspace_condition U X := by
  simp [tensor_subspace_condition, zmod_two_by_two_matrix_pairing]

theorem sum_lattice_phase (U : Sub p) (Y : residue_ring_mod_nat p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0) =
      if tensor_subspace_condition U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [matrix_pairing_symmetric, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [tensor_subspace_condition, not_forall] at h
    obtain ⟨Z, int_109, eva_108⟩ := h
    have h1 : ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact eva_108 (by rw [matrix_pairing_symmetric]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right int_109, trace_pair_decomposition, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def field_range_le_of_ratios_generate (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem imaginary_axis_sq (t : ℝ) (ht : 0 < t) : (field_range_le_of_ratios_generate t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [field_range_le_of_ratios_generate, mul_pow]

omit [Fact p.Prime] in
theorem q_parameter_pow_imaginary_axis (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (field_range_le_of_ratios_generate t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [field_range_le_of_ratios_generate, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem inversion_imaginary_axis (t : ℝ) (ht : 0 < t) : ModularGroup.S • field_range_le_of_ratios_generate t ht = field_range_le_of_ratios_generate t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [field_range_le_of_ratios_generate, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def weight_add (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def exists_diagonalizing_matrix (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem rational_shadow_estimate {G : residue_ring_mod_nat p → ℍ → ℂ} {g : ℕ → residue_ring_mod_nat p → ℂ} (hG : modular_expansion_condition G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (weight_add y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (exists_diagonalizing_matrix p i y m : ℂ) * ∑ X, if tensor_subspace_condition U X then g m X else 0) (-s) := by
  obtain ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : residue_ring_mod_nat p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (field_range_le_of_ratios_generate t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (parabolic_lie_automorphism_exp_of_nilpotent_ad X).2 (field_range_le_of_ratios_generate t ht)
      simp only [pow_zero, one_mul, q_parameter_pow_imaginary_axis] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold weight_add
    congr 1
    field_simp, ?_⟩
  have h := (key (tensor_subspace_condition U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold exists_diagonalizing_matrix
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (field_range_le_of_ratios_generate _ (inv_pos.2 ht)) else 0) = (field_range_le_of_ratios_generate _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0) * G Y (field_range_le_of_ratios_generate _ ht)) := fun X => by
      rw [← inversion_imaginary_axis _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_lattice_phase, hU]
    simp only [imaginary_axis_sq, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : residue_ring_mod_nat p, if tensor_subspace_condition U X then G X (field_range_le_of_ratios_generate _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end PrimeValuations.decode_assignment
