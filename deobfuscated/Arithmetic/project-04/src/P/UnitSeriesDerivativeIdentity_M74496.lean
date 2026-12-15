module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace Corollaries_1

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def unit_series_part (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem unit_series_derivative_identity (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * unit_series_part u := by
  have h := u.mul_inv
  rw [unit_series_part]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem log_deriv_mul_5 (u v : (PowerSeries A)ˣ) : unit_series_part (u * v) = unit_series_part u + unit_series_part v := by
  have hu := u.mul_inv
  have wed_100 := v.mul_inv
  simp only [unit_series_part, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, wed_100, mul_one, mul_one, add_comm]

private theorem log_deriv_one_1 : unit_series_part (1 : (PowerSeries A)ˣ) = 0 := by
  simp [unit_series_part]

private noncomputable def power_series_log_derivative_hom : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (unit_series_part u)
  map_one' := by rw [log_deriv_one_1, ofAdd_zero]
  map_mul' u v := by rw [log_deriv_mul_5, ofAdd_add]

theorem log_deriv_zpow_2 (u : (PowerSeries A)ˣ) (e : ℤ) :
    unit_series_part (u ^ e) = C (e : A) * unit_series_part u := by
  have h := map_zpow (power_series_log_derivative_hom (A := A)) u e
  change Multiplicative.ofAdd (unit_series_part (u ^ e)) = Multiplicative.ofAdd (unit_series_part u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem log_derivative_prod_zpow {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    unit_series_part (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * unit_series_part (u i) := by
  have h := map_prod (power_series_log_derivative_hom (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (unit_series_part (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (unit_series_part (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => log_deriv_zpow_2 (u i) (e i)

end Corollaries_1
