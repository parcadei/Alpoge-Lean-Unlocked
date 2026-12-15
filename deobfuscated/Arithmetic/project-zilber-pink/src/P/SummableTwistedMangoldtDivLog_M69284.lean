import Mathlib
import P.LseriesLogConvolution_M20614

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem summable_twisted_mangoldt_div_log {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  have exh_100 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h_le_3902 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h_le_3902,
    Real.norm_of_nonneg exh_100]
  calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n
      ≤ 1 * Real.log n / Real.log n := by
        gcongr
        exact χ.norm_le_one n
    _ ≤ 1 := by rw [one_mul]; exact div_self_le_one _

theorem dirichlet_l_function_eq_exp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s =
      exp (LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, DirichletCharacter.LSeries_eq_exp_LSeries χ hs]

end SchemeSetting_1

end Deduction_1
