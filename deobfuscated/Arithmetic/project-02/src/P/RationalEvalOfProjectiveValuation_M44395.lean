import P.AevalPderivPolynomialAeval_M24923

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4

private theorem derivative_coeff_eq (f : ℂ⸨X⸩) (n : ℤ) : (aev_100 f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem derivative_of_power_series_2 (F : PowerSeries ℂ) :
    aev_100 (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [derivative_coeff_eq, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem laurent_deriv_single_mul (m : ℤ) (h : ℂ⸨X⸩) :
    aev_100 (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * aev_100 h := by
  ext n
  simp only [HahnSeries.coeff_add, derivative_coeff_eq, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem single_add_eq_mul (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem laurent_deriv_mul (f g : ℂ⸨X⸩) : aev_100 (f * g) = aev_100 f * g + f * aev_100 g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : aev_100 (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      aev_100 (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * aev_100 (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, derivative_of_power_series_2, derivative_of_power_series_2, derivative_of_power_series_2, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [single_add_eq_mul]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, laurent_deriv_single_mul, laurent_deriv_single_mul, laurent_deriv_single_mul, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← single_add_eq_mul]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← single_add_eq_mul]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    single_add_eq_mul a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    single_add_eq_mul b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem deriv_constant_eq_zero (c : ℂ) : aev_100 (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [derivative_coeff_eq, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def period_derivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := aev_100
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, laurent_deriv_mul, deriv_constant_eq_zero, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (aev_100 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), deriv_constant_eq_zero]
  leibniz' f g := by
    change aev_100 (f * g) = f • aev_100 g + g • aev_100 f
    rw [laurent_deriv_mul, smul_eq_mul, smul_eq_mul]; ring

theorem period_derivation_eq_coordinate (f : ℂ⸨X⸩) : period_derivation f = aev_100 f := rfl

theorem derivation_aeval_chain_rule (P : ℂ[X]) (y : ℂ⸨X⸩) : aev_100 (aeval y P) = aeval y (derivative P) * aev_100 y := by
  rw [← period_derivation_eq_coordinate, Derivation.map_aeval, smul_eq_mul, period_derivation_eq_coordinate]

theorem laurent_deriv_ne_zero {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : aev_100 f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [derivative_coeff_eq, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem rational_eval_of_projective_valuation {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have tan_101 : p /ₘ (X - C r) ≠ 0 := by
      intro tan_101; rw [tan_101, mul_zero] at hq; exact hp hq.symm
    have exists_weighted_homogeneous_monic_relation : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) tan_101
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih tan_101 exists_weighted_homogeneous_monic_relation)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
