module
public import P.MatrixFactor_M98314

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma mem_normalized_lattice_iff {τ : ℍ} {x : ℂ} :
    x ∈ (period_pair_of_tau τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [period_pair_of_tau]

private lemma prescribed_denominator_ne_zero (hX : PrescribedLocalFactors X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at has_fderiv_at_im_of_has_deriv_at
  have hc : X 1 0 = 0 := by
    rcases has_fderiv_at_im_of_has_deriv_at with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using twisted_real_part_cosine_bound
  have dif_105 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at dif_105
  simp at dif_105

private lemma local_matrix_factor_formula (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [matrix_factor, div_eq_iff (prescribed_denominator_ne_zero hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma local_matrix_factor_mul_tau (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [matrix_factor, div_mul_eq_mul_div, div_eq_iff (prescribed_denominator_ne_zero hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem matrix_factor_ne_zero (hX : PrescribedLocalFactors X τ₁ τ₂) : matrix_factor X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (prescribed_denominator_ne_zero hX)

theorem period_mem_root_relation (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ ∈ root_relation_subgroup (period_pair_of_tau τ₁) (period_pair_of_tau τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := mem_normalized_lattice_iff.1 hω
  refine mem_normalized_lattice_iff.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * local_matrix_factor_formula hX - (n : ℂ) * local_matrix_factor_mul_tau hX

theorem matrix_factor_mul_period_sub_mem_lattice (hX : PrescribedLocalFactors X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    matrix_factor X τ₁ * scaled_period_vector p v τ₁ -
      scaled_period_vector p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (period_pair_of_tau τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have h_ne_zero_112 := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' h_ne_zero_112
  refine mem_normalized_lattice_iff.2 ⟨-k₀, k₁, ?_⟩
  rw [scaled_period_vector, scaled_period_vector, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * h_ne_zero_112 - ((v 0).val : ℂ) * local_matrix_factor_formula hX +
    ((v 1).val : ℂ) * local_matrix_factor_mul_tau hX

theorem prescribed_local_factors_mul (h₁ : PrescribedLocalFactors X τ₁ τ₂) (h₂ : PrescribedLocalFactors X' τ₂ τ₃) : PrescribedLocalFactors (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem matrix_factor_mul (h₁ : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor (X' * X) τ₁ = matrix_factor X' τ₂ * matrix_factor X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [matrix_factor, matrix_factor, matrix_factor, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end Corollaries_1.SubspaceDegree
