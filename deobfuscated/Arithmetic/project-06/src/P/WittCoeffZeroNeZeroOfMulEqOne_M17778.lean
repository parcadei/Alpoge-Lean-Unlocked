import P.LogResidueNormAndArithmeticBounds_M47644

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace unit_power_eval_nonvanishing_condition

theorem eval_witt_variable_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : WittCoordinateLift p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem witt_coeff_zero_ne_zero_of_mul_eq_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end unit_power_eval_nonvanishing_condition

theorem unit_power_eval_nonvanishing : unit_power_eval_nonvanishing_condition := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, unit_power_eval_nonvanishing_condition.eval_witt_variable_2]
  exact pow_ne_zero _ (pow_ne_zero _ (unit_power_eval_nonvanishing_condition.witt_coeff_zero_ne_zero_of_mul_eq_one ha))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
