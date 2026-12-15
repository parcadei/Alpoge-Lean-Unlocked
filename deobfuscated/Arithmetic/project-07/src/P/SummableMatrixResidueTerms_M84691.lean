module
public import P.MatrixFourierTransform_M19468

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma has_sum_prod_finite_right {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun m768693 : ℕ × ι => F m768693.2 m768693.1) (∑ i, s i) := by
  have hF : (fun m768693 : ℕ × ι => F m768693.2 m768693.1) = fun m768693 => ∑ i, if m768693.2 = i then F i m768693.1 else 0 := by
    funext m768693
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ h_le_2117
    have hji : j ≠ i := fun hji => h_le_2117 ⟨m, by simp [hji]⟩
    simp [hji]

private lemma matrix_pairing_neg_swap (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing (-Y) X = -zmod_two_by_two_matrix_pairing X Y := by
  simp only [zmod_two_by_two_matrix_pairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma sum_add_char_orthogonal_hyperplane (hL : matrix_fourier_inversion_and_hyperplane_sum) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if zmod_two_by_two_matrix_pairing X ψ = 0 then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have h_loc_17868 : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [matrix_pairing_neg_swap, h_loc_17868] at h
  exact h

variable (p) in
private noncomputable def upper_half_plane_basepoint : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma complex_sqrt_prime_sq : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma imaginary_base_point_sq : ((upper_half_plane_basepoint p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [upper_half_plane_basepoint, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    complex_sqrt_prime_sq]
  ring

private lemma q_param_imaginary_base_point :
    Function.Periodic.qParam p (upper_half_plane_basepoint p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [upper_half_plane_basepoint, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma q_param_inverted_base_point :
    Function.Periodic.qParam p ((ModularGroup.S • upper_half_plane_basepoint p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := complex_sqrt_prime_sq.symm
  simp only [upper_half_plane_basepoint, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma complex_cast_exp_pow (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem modular_expansion_condition.summable_matrix_residue_terms (hL : matrix_fourier_inversion_and_hyperplane_sum) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : modular_expansion_condition G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(matrix_residue_weight ψ mem_span_variables_of_constant_coeff_zero.2 mem_span_variables_of_constant_coeff_zero.1 : ℂ) * g mem_span_variables_of_constant_coeff_zero.1 mem_span_variables_of_constant_coeff_zero.2‖) ∧
      HasSum (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (matrix_residue_weight ψ mem_span_variables_of_constant_coeff_zero.2 mem_span_variables_of_constant_coeff_zero.1 : ℂ) * g mem_span_variables_of_constant_coeff_zero.1 mem_span_variables_of_constant_coeff_zero.2) 0 := by
  classical
  obtain ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, -, hS⟩ := hG
  have h_loc_13721 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • upper_half_plane_basepoint p)) := by
    intro X
    have h := (parabolic_lie_automorphism_exp_of_nilpotent_ad X).2 (ModularGroup.S • upper_half_plane_basepoint p)
    simp only [pow_zero, one_mul, q_param_inverted_base_point, complex_cast_exp_pow] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have hei_109 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (upper_half_plane_basepoint p)) := by
    intro X
    have h := (parabolic_lie_automorphism_exp_of_nilpotent_ad X).2 (upper_half_plane_basepoint p)
    simp only [pow_zero, one_mul, q_param_imaginary_base_point, complex_cast_exp_pow] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if zmod_two_by_two_matrix_pairing X ψ = 0 then G X (ModularGroup.S • upper_half_plane_basepoint p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (upper_half_plane_basepoint p) else 0) with h_arg_4937
  have hf : ∀ X, HasSum (fun m : ℕ => (matrix_residue_weight ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((h_loc_13721 X).mul_left (if zmod_two_by_two_matrix_pairing X ψ = 0 then 1 else 0)).add
      ((hei_109 X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [matrix_residue_weight]
      split_ifs <;> push_cast <;> ring
    · simp only [h_arg_4937]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if zmod_two_by_two_matrix_pairing X ψ = 0 then G X (ModularGroup.S • upper_half_plane_basepoint p) else 0) =
        ((upper_half_plane_basepoint p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if zmod_two_by_two_matrix_pairing X ψ = 0 then ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) else 0) * G Y (upper_half_plane_basepoint p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [h_arg_4937, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_add_char_orthogonal_hyperplane hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      imaginary_base_point_sq]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (has_sum_prod_finite_right fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := has_sum_prod_finite_right hf
    rw [hsum] at h
    exact h

end Corollaries_1
