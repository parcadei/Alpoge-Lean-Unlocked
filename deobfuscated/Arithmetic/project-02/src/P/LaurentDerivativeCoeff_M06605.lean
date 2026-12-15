import P.ModelLiftingPrinciples_M49747

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.ring_lift_compatible.intermediate_integrality_condition
open Genus_1

section Ring

variable {R : Type} [CommRing R]

private theorem laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem laurent_derivative_single (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [laurent_derivative_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem derivative_single_mul (k : ℤ) (c : R) (g : R⸨X⸩) :
    LaurentSeries.derivative R (single k c * g) =
      single (k - 1) ((k : R) * c) * g + single k c * LaurentSeries.derivative R g := by
  ext n
  rw [HahnSeries.coeff_add, laurent_derivative_coeff, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, laurent_derivative_coeff, show n - (k - 1) = n + 1 - k by ring,
    show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

private theorem derivative_of_power_series (F : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R F) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) F) := by
  ext n
  rw [laurent_derivative_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), mul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast]
    push_cast
    ring

private theorem eq_single_mul_power_series_part (f : R⸨X⸩) :
    f = single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurent_derivative_mul (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, F, rfl⟩ : ∃ (a : ℤ) (F : PowerSeries R), f = single a 1 * HahnSeries.ofPowerSeries ℤ R F := ⟨_, _, eq_single_mul_power_series_part f⟩
  obtain ⟨b, G, rfl⟩ : ∃ (b : ℤ) (G : PowerSeries R), g = single b 1 * HahnSeries.ofPowerSeries ℤ R G := ⟨_, _, eq_single_mul_power_series_part g⟩
  have hab : (single a (1 : R) : R⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hsum : (single (a + b - 1) (((a + b : ℤ) : R) * 1) : R⸨X⸩) =
      single (a - 1) ((a : R) * 1) * single b 1 + single a 1 * single (b - 1) ((b : R) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, show a - 1 + b = a + b - 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  have height_bound_prod : single a (1 : R) * HahnSeries.ofPowerSeries ℤ R F * (single b 1 * HahnSeries.ofPowerSeries ℤ R G) =
      single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (F * G) := by
    rw [← hab, map_mul]
    ring
  rw [height_bound_prod, derivative_single_mul, derivative_single_mul, derivative_single_mul, derivative_of_power_series, derivative_of_power_series,
    derivative_of_power_series, Derivation.leibniz, hsum, ← hab, smul_eq_mul, smul_eq_mul, map_add,
    map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul (HahnSeries.ofPowerSeries ℤ R),
    map_mul (HahnSeries.ofPowerSeries ℤ R)]
  ring

end Ring

section Field

variable {E : Type} [Field E]

private theorem mul_coeff_zero_of_outside_bound {a b : ℤ} {x y : E⸨X⸩} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨hi, hj, hs⟩ := hij
  have ha : a ≤ weighted_polynomial_degree.1 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hi (hx _ (by omega))
  have hb : b ≤ weighted_polynomial_degree.2 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hj (hy _ (by omega))
  omega

private theorem derivative_coeff_eq_zero_of_le {y : E⸨X⸩} (hy : ∀ m < 0, y.coeff m = 0) :
    ∀ m < 0, (LaurentSeries.derivative E y).coeff m = 0 := by
  intro m hm
  rw [laurent_derivative_coeff]
  rcases (show m + 1 < 0 ∨ m + 1 = 0 by omega) with h | h
  · rw [hy _ h, mul_zero]
  · rw [h]
    simp

private def local_derivation_defect (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ :=
  LaurentSeries.derivative E (Φ y) - Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1))

variable {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}

private theorem local_derivation_defect_add (x y : E⸨X⸩) : local_derivation_defect Φ (x + y) = local_derivation_defect Φ x + local_derivation_defect Φ y := by
  simp only [local_derivation_defect, map_add]
  ring

private theorem local_derivation_defect_sum {ι : Type} (s : Finset ι) (t : ι → E⸨X⸩) :
    local_derivation_defect Φ (∑ i ∈ s, t i) = ∑ i ∈ s, local_derivation_defect Φ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [local_derivation_defect]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, local_derivation_defect_add, ih]

private theorem logarithmic_derivative_product_error (x y : E⸨X⸩) : local_derivation_defect Φ (x * y) = Φ x * local_derivation_defect Φ y + Φ y * local_derivation_defect Φ x := by
  simp only [local_derivation_defect, map_mul, laurent_derivative_mul, map_add]
  ring

private theorem derivation_defect_constant (c : E) : local_derivation_defect Φ (single 0 c) = 0 := by
  rw [local_derivation_defect, laurent_derivative_single, ← algebra_map_eq_single_zero_3, AlgEquiv.commutes, algebra_map_eq_single_zero_3,
    laurent_derivative_single]
  simp

private theorem derivation_defect_uniformizer : local_derivation_defect Φ (single 1 1) = 0 := by
  rw [local_derivation_defect, laurent_derivative_single]
  simp

private theorem derivation_defect_single (k : ℕ) : local_derivation_defect Φ (single (k : ℤ) 1) = 0 := by
  induction k with
  | zero => exact derivation_defect_constant 1
  | succ k ih =>
    rw [show (single ((k + 1 : ℕ) : ℤ) (1 : E) : E⸨X⸩) = single (k : ℤ) 1 * single 1 1 by
      rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl, logarithmic_derivative_product_error, ih, derivation_defect_uniformizer]
    simp

private theorem derivation_defect_single_1 (k : ℤ) (c : E) : local_derivation_defect Φ (single k c) = 0 := by
  have hk : local_derivation_defect Φ (single k 1) = 0 := by
    rcases le_or_gt 0 k with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact derivation_defect_single n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have h1 : (single k (1 : E) : E⸨X⸩) * single (n : ℤ) 1 = single 0 1 := by
        rw [HahnSeries.single_mul_single, mul_one, show k + n = 0 by omega]
      have h2 := congrArg (local_derivation_defect Φ) h1
      rw [logarithmic_derivative_product_error, derivation_defect_single, derivation_defect_constant, mul_zero, zero_add] at h2
      have eva_108 : Φ (single (n : ℤ) 1) ≠ 0 := by
        rw [Ne, map_eq_zero_iff Φ Φ.injective]
        exact HahnSeries.single_ne_zero one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left eva_108
  rw [show (single k c : E⸨X⸩) = single 0 c * single k 1 by rw [HahnSeries.single_mul_single, zero_add, mul_one],
    logarithmic_derivative_product_error, hk, derivation_defect_constant]
  simp

private theorem power_series_eq_truncation_add_tail (H : PowerSeries E) (N : ℕ) :
    H = ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i H) * PowerSeries.X ^ i +
      PowerSeries.X ^ N * PowerSeries.mk fun i => PowerSeries.coeff (i + N) H := by
  ext m
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
  by_cases hm : m < N
  · rw [if_pos hm, if_neg (by omega), add_zero]
  · rw [if_neg hm, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

variable {μ : Eˣ}

private theorem coeff_map_eq_zero_below (hΦ : has_unit_multiplier μ Φ) {n : ℤ} {y : E⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    ∀ m < n, (Φ y).coeff m = 0 :=
  (hΦ n y hy).1

private theorem derivation_defect_power_series (hΦ : has_unit_multiplier μ Φ) (H : PowerSeries E) : local_derivation_defect Φ (H : E⸨X⸩) = 0 := by
  ext n
  rw [HahnSeries.coeff_zero]
  set N := n.toNat + 1
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + N) H
  have hsplit := congrArg (fun P : PowerSeries E => (P : E⸨X⸩)) (power_series_eq_truncation_add_tail H N)
  simp only [map_add, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hsplit
  have hneg : ∀ m < 0, (T : E⸨X⸩).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  have hT : ∀ m < 0, (local_derivation_defect Φ (T : E⸨X⸩)).coeff m = 0 := by
    intro m hm
    have blo_104 : ∀ m < 0, (LaurentSeries.derivative E (Φ (single 1 1))).coeff m = 0 := by
      refine derivative_coeff_eq_zero_of_le fun m hm => coeff_map_eq_zero_below hΦ (n := 1) (fun m hm => ?_) m (by omega)
      rw [HahnSeries.coeff_single, if_neg (by omega)]
    have h1 := derivative_coeff_eq_zero_of_le (coeff_map_eq_zero_below hΦ hneg) m hm
    have h2 := mul_coeff_zero_of_outside_bound (coeff_map_eq_zero_below hΦ (derivative_coeff_eq_zero_of_le hneg)) blo_104 m (by omega)
    rw [local_derivation_defect, HahnSeries.coeff_sub, h1, h2, sub_zero]
  have hN : ∀ m < (N : ℤ), (Φ (single (N : ℤ) 1)).coeff m = 0 :=
    coeff_map_eq_zero_below hΦ fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have ten_101 : ∀ k : ℕ, (single (1 : ℤ) (1 : E) : E⸨X⸩) ^ k = single (k : ℤ) 1 := fun k => by
    rw [HahnSeries.single_pow]
    simp
  simp only [ten_101] at hsplit
  rw [hsplit, local_derivation_defect_add, local_derivation_defect_sum, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [logarithmic_derivative_product_error, derivation_defect_single_1, mul_zero, add_zero]
    exact mul_coeff_zero_of_outside_bound hN hT n (by omega)
  · rw [HahnSeries.C_apply, HahnSeries.single_mul_single, derivation_defect_single_1]

theorem laurent_derivative_chain_rule {E : Type} [Field E] {μ : Eˣ} {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}
    (hΦ : has_unit_multiplier μ Φ) (y : E⸨X⸩) : LaurentSeries.derivative E (Φ y) =
      Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1)) := by
  have h : local_derivation_defect Φ y = 0 := by
    rw [eq_single_mul_power_series_part y, logarithmic_derivative_product_error, derivation_defect_power_series hΦ, derivation_defect_single_1]
    simp
  exact sub_eq_zero.mp h

end Field

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.ring_lift_compatible.intermediate_integrality_condition
