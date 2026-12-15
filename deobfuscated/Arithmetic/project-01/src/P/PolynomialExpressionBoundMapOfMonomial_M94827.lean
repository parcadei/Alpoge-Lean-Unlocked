import Mathlib
set_option autoImplicit false

namespace CanonicalHeights_1.P.Mat_100
open Matrix
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {H H' : Matrix n n ℂ}

omit [DecidableEq n] in
theorem eventually_exists_algebraic_model (H : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ H *ᵥ (Complex.I • z)).im = (star w ⬝ᵥ H *ᵥ z).re := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]

theorem ext (h : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = (star w ⬝ᵥ H' *ᵥ z).im) : H = H' := Matrix.ext fun i j => by
  simpa using Complex.ext ((eventually_exists_algebraic_model H (Pi.single j 1) (Pi.single i 1)).symm.trans ((h _ _).trans (eventually_exists_algebraic_model H' _ _))) (h _ _)

omit [DecidableEq n] in
theorem polynomial_expression_bound_map_of_monomials (k : ℕ) (H H' : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ (k • H) *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im ∧
    (star w ⬝ᵥ (k • H - H') *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im - (star w ⬝ᵥ H' *ᵥ z).im := by
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_im]
  simp

omit [DecidableEq n] in
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (k : ℕ) (p : H.PosSemidef) (d : ∀ z, H *ᵥ z = 0 → z = 0) (q : H'.IsHermitian)
    (l : ∀ z, (star z ⬝ᵥ H' *ᵥ (Complex.I • z)).im ≤ k * (star z ⬝ᵥ H *ᵥ (Complex.I • z)).im) : ((k + 1) • H - H').PosDef := by
  have h : ((k + 1) • H - H').IsHermitian := IsHermitian.sub (by rw [IsHermitian, conjTranspose_nsmul, p.isHermitian.eq]) q
  refine .of_dotProduct_mulVec_pos h fun z z0 => Complex.pos_iff.2 ⟨?_, (h.im_star_dotProduct_mulVec_self z).symm⟩
  have a := (Complex.pos_iff.1 ((p.dotProduct_mulVec_nonneg z).lt_of_ne fun e => z0 (d z (p.dotProduct_mulVec_zero_iff.1 e.symm)))).1
  have := l z
  rw [← eventually_exists_algebraic_model] at a ⊢
  rw [(polynomial_expression_bound_map_of_monomials _ _ _ _ _).2]
  push_cast
  linarith

end CanonicalHeights_1.P.Mat_100
