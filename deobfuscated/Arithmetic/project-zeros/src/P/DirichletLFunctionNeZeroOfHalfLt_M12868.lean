module

public import P.ExistsPrimeLogSeriesExtension_M40976
public import P.PrimeSumDerivativeComparison_M34966
public import P.HasDerivAtPrimeSeries_M03468
public import P.NormShiftedThetaTermLe_M44668
public import P.IsOpenRightHalfPlane_M66954

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

theorem dirichlet_l_function_ne_zero_of_half_lt (hB : dirichlet_continuation_condition_1) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, h_loc_19712, h_loc_11510⟩ := exists_prime_log_series_extension hB hχ
  obtain ⟨h, h_le_545, h_loc_17143⟩ := l_function_eq_exp_prime_sum_add χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := has_deriv_at_prime_series (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [h_loc_11510 w hw]
    simpa using hd
  obtain ⟨Z, h_diff_52, h_loc_625, hZne⟩ := prime_sum_derivative_comparison 0 h_le_545 h_loc_19712 hP h_loc_17143
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have h_loc_5482 := eq_on_half_plane_of_eq_right (by norm_num) h_diff_52 hL
    (fun w hw => by simpa using h_loc_625 w hw)
  rw [← h_loc_5482 hs]
  exact hZne s hs

end com_125.InvariantPolynomialCorrespondence
