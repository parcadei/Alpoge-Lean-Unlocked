import P.AevalPderivPolynomialAeval_M24923
import P.LaurentConditionOfNotMem_M10030

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : FixedPairDecomposition R g}

theorem mem_ring_of_mem_all_fibers (cl : Bou_101) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := exists_laurent_order_bound y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : map_cell_measure (ρ p) y = map_cell_measure (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, map_cell_measure_smul]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => smul_mem_of_projector_data _ (family_mem_ring C j)

theorem exists_universal_laurent_series (C : FixedPairDecomposition R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, map_cell_measure ρ η = weight_pairing_of_twisted_conjugacy (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.card_mul_error_le) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.card_mul_error_le) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [map_laurent_series_eq, HahnSeries.map_coeff, weight_pairing_of_twisted_conjugacy, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem map_hahn_single (ρ : R →+* ℂ) (n : ℤ) (c : R) : map_cell_measure ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [map_laurent_series_eq]
  · simp [map_laurent_series_eq, h]

theorem normalized_gap_specialization (cl : Bou_101) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.theta_value_entry_nonvanishing) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, PeriodicSubmodule (φ p) (a p) (D.map (ρ p)) (weight_pairing_of_twisted_conjugacy (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := exists_universal_laurent_series C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = map_cell_measure (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : aev_100 (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, map_bivariate_aeval, map_hahn_single, map_hahn_single, map_one, hη, ← hφ p, ← coe_aeval_intermediate_field, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, mem_ring_of_mem_all_fibers cl hρ hC fun p => (h p).subst (a p).2, h⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
