import P.MapOfEquivAddSmul_M83433
import P.IntegralAndMinpolyDegreeLe_M51640

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace minpoly_coefficient_bound
open Polynomial

theorem minpoly_coeff_le_exp {n m : ℕ} {π : Fin (n + 1) → Fin (n + 1)} {w : Fin (n + 1) → ℂ}
    (hw : NumberFieldIdeals_1.IntegralConjugateFamily m π w)
    {L : ℝ} (hL : 0 ≤ L) (hs : ‖w‖ ≤ Real.exp L) (i : ℕ) :
    |((minpoly ℚ (w 0)).coeff i : ℝ)| ≤ 2 ^ (n + 1) * Real.exp ((n + 1) * L) := by
  have h0 : IsIntegral ℚ (w 0) := hw.integral.tower_top
  have hd : (minpoly ℚ (w 0)).natDegree ≤ n + 1 := (NumberFieldIdeals_1.polynomial_absolute_value_bound.integral_and_minpoly_degree_le hw 0).2.2
  have hroots : ∀ y ∈ ((minpoly ℚ (w 0)).map (algebraMap ℚ ℂ)).roots, ‖y‖ ≤ Real.exp L := by
    intro y hy
    have hy' : aeval y (minpoly ℚ (w 0)) = 0 := by
      rw [mem_roots (map_monic_ne_zero (minpoly.monic h0)), IsRoot, eval_map_algebraMap] at hy
      exact hy
    obtain ⟨b, rfl⟩ := (hw.conjugate y).1 hy'
    exact (norm_le_pi_norm w b).trans hs
  have h := coeff_le_of_roots_le i (minpoly.monic h0) (IsAlgClosed.splits _) hroots
  rw [coeff_map, eq_ratCast (algebraMap ℚ ℂ), Complex.norm_ratCast] at h
  have hB : 1 ≤ Real.exp L := Real.one_le_exp hL
  have h1 : Real.exp L ^ ((minpoly ℚ (w 0)).natDegree - i) ≤ Real.exp ((n + 1) * L) := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_right₀ hB (by omega)
  have h2 : (((minpoly ℚ (w 0)).natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by
    have := (Nat.choose_le_two_pow (minpoly ℚ (w 0)).natDegree i).trans
        (Nat.pow_le_pow_right (by norm_num) hd)
    exact_mod_cast this
  calc _ ≤ _ := h
    _ ≤ Real.exp ((n + 1) * L) * 2 ^ (n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := mul_comm _ _

theorem two_pow_mul_exp_le_exp_succ (n : ℕ) (L : ℝ) :
    (2 : ℝ) ^ (n + 1) * Real.exp ((n + 1) * L) ≤ Real.exp ((n + 1) * (L + 1)) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : (2 : ℝ) ^ (n + 1) ≤ Real.exp ((n + 1 : ℕ) * (1 : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he _
  have hsplit : Real.exp ((n + 1) * (L + 1)) = Real.exp ((n + 1 : ℕ) * (1 : ℝ)) * Real.exp
      ((n + 1) * L) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem minpoly_rat_coeff_eq_int_cast {n m : ℕ} {π : Fin (n + 1) → Fin (n + 1)} {w : Fin (n + 1) → ℂ}
    (hw : NumberFieldIdeals_1.IntegralConjugateFamily m π w)
    (i : ℕ) : (minpoly ℚ (w 0)).coeff i = (((minpoly ℤ (w 0)).coeff i : ℤ) : ℚ) := by
  have int_109 : minpoly ℚ (w 0) = (minpoly ℤ (w 0)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw.integral
  rw [int_109, coeff_map, eq_intCast]

end ExplicitBounds_1.CountingFieldsBounds_1.minpoly_coefficient_bound

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
open Polynomial

theorem minpoly_coefficient_bound_holds : minpoly_coefficient_bound := by
  intro n m π L z hL hz hs
  refine ⟨(NumberFieldIdeals_1.polynomial_absolute_value_bound.integral_and_minpoly_degree_le hz 0).2.2, fun i => ⟨(minpoly ℤ (z 0)).coeff i,
    minpoly_coefficient_bound.minpoly_rat_coeff_eq_int_cast hz i, ?_⟩⟩
  have h := minpoly_coefficient_bound.minpoly_coeff_le_exp hz hL hs i
  rw [minpoly_coefficient_bound.minpoly_rat_coeff_eq_int_cast hz i, Rat.cast_intCast] at h
  exact h.trans (minpoly_coefficient_bound.two_pow_mul_exp_le_exp_succ n L)

end ExplicitBounds_1.CountingFieldsBounds_1
