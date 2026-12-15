import P.ModelLiftingPrinciples_M15797
import P.TripleCoordinateTermNonneg_M60780
import P.PrimePowerWindowAuxBounds_M71265
import P.LaurentEqShiftPowerSeries_M50931
import P.OneAddPowLeLinear_M96282

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

open PowerSeriesSeminorm FinsetCard IntFinset_1 polynomial_degree_bound_condition_1

private theorem iterate_dominates_quadratic (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem finite_bound_holds : boundedness_hypothesis := by
  intro hS _ R _ ν a s t y z Φ ha is_unit_of_invertible_change hat h_loc_14326 h_arg_4450 hΦ h_loc_10489 hy hz
  obtain ⟨W, V, hWV, polynomial_condition_6, h_loc_13875, h_lt_693⟩ := exists_hahn_substitution_on_monomials hΦ
  have hΦs : has_unit_multiplier (1 : Rˣ)⁻¹ Φ.symm := (((hS.submodule_eq_2 R).2 1).2 Φ hΦ).1
  have h_loc_13305 : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ h_loc_13305
  rw [← h_loc_10489, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨h_loc_14805, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with h_loc_18443
  have h_loc_18099 : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [coeff_single_mul_power_series]
    split_ifs with hm
    · rw [h_loc_18443, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact h_loc_14805 m (by omega)
  have h_loc_17364 : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [h_loc_18099, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have h_loc_719 : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← h_loc_17364, map_mul, h_loc_13875 a, h_loc_10489, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← coeff_substitution_of_power_series hΦ h_loc_13875 E n, h_loc_719, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [h_loc_18443, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have pol_110 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have scaled_root_bound := power_series_coefficient_estimate ν h_loc_14326 ha hat h_arg_4450 pol_110 (one_le_pow₀ (by norm_num)) pol_110 polynomial_condition_6 hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with h_loc_10744
  have hK : 0 < K := by positivity
  have noe_100 := coeff_pow_seminorm_bounds ν h_loc_14326 (r := 1 / K) (by positivity) hWV polynomial_condition_6 scaled_root_bound
  have hsS : s ≤ ex^[6] s := iterate_dominates_quadratic 6 s
  have h_loc_16280 := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => h_loc_16280 n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [h_loc_16280 _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have hlo_148 : p ≤ w := by omega
  rw [coeff_eq_sum_of_truncation hΦ z hz.1 (lt_add_one _), hp]
  have h_mem_258 : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have h_loc_5629 : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have ten_101 : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, h_loc_13875, coeff_single_mul_power_series]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact ten_101 (q - s) (by omega) _ fun n => (noe_100 (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, h_lt_693, coeff_single_mul_power_series]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact ten_101 (s - q) (by omega) _ fun n => (noe_100 (s - q) n).2
  rw [h_mem_258]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((product_le_iterated_exponential s a p is_unit_of_invertible_change).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := h_loc_5629 q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [h_loc_10744]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
