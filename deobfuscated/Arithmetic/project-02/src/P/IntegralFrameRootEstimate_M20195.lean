import P.AevalPderivPolynomialAeval_M24923
import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem order_derivative_of_pole {y : ℂ⸨X⸩} (hk : 0 < k) (hy : laurent_series_condition k y) :
    aev_100 y ≠ 0 ∧ (aev_100 y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (aev_100 y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (aev_100 y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    order_eq_neg_of_coeff_ne_zero (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem order_and_leading_coeff_aeval {y : ℂ⸨X⸩} (hk : 0 < k) (hy : laurent_series_condition k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have wed_100 : ∀ i ∈ Finset.range (D.natDegree + 1), laurent_series_condition (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [aeval_eq_sum_range_1 y D.natDegree.lt_succ_self, coeff_sum_eq_of_max_weight (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) wed_100 (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, order_eq_neg_of_coeff_ne_zero ?_ h1⟩
  rw [aeval_eq_sum_range_1 y D.natDegree.lt_succ_self]
  exact laurent_order_bound_sum_smul (w := fun i => i * k) wed_100 fun i hi h => hlt i hi (by exact_mod_cast h)

theorem PeriodicSubmodule.integral_frame_root_estimate {ω : ℂ⸨X⸩} (h : PeriodicSubmodule φ 0 D ω) (hk : 0 < k) (hφ : laurent_series_condition k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [coe_aeval_intermediate_field, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (order_and_leading_coeff_aeval hk hφ h.1).1

theorem PeriodicSubmodule.map_quadratic_form {ω : ℂ⸨X⸩} (h : PeriodicSubmodule φ a D ω) (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [coe_aeval_intermediate_field] at h2
  obtain ⟨hd, hd'⟩ := order_derivative_of_pole hk hφ
  obtain ⟨he, lie_bracket_eq_zero_of_ne⟩ := order_and_leading_coeff_aeval hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', lie_bracket_eq_zero_of_ne] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
