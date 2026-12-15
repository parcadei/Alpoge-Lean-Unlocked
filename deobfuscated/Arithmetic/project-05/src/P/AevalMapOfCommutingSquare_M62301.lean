module
public import P.PolynomialHeightBound_M37832
public import P.SeparableCompXAddConst_M40192

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FinitePolynomialEstimates

namespace separable_shift_product

theorem aeval_map_of_commuting_square (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem coprime_polynomial_translates (hR : finite_root_condition) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [aeval_map_of_commuting_square, aeval_map_of_commuting_square] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end separable_shift_product

theorem separable_shift_product_of_finite_roots (hR : finite_root_condition) : separable_shift_product := by
  intro f H hf hH S hS
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [prime_polynomial_condition_8.map_shift_product_rat]
  exact separable_prod' (fun s hs t ht eva_108 => separable_shift_product.coprime_polynomial_translates hR eq_zero_of_rat_mul_integral hH (hS s hs t ht eva_108))
    (fun s _ => prime_polynomial_condition_8.separable_comp_x_add_const hf _)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
