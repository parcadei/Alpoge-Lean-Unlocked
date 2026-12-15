module
public import P.CoeShiftDiv_M96580
public import P.SummableDivNatMulPow_M85175

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_translates_integral_fourier_series {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, integral_fourier_series a (upper_half_plane_shift_div h i τ) = integral_fourier_series (fun n => a (h * n)) τ := by
  have log_height_linear_family : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with h_arg_9354
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with h_arg_5646
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have h_loc_7383 : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [h_arg_5646, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i : ℕ, Function.Periodic.qParam 1 (upper_half_plane_shift_div h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, coe_shift_div hh, h_arg_9354, h_arg_5646, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have h_loc_24468 : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have eva_108 : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq eva_108, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with h_arg_11927
  have hswap : ∑ i ∈ Finset.range h, integral_fourier_series a (upper_half_plane_shift_div h i τ) = ∑' n : ℕ, g n := by
    simp only [integral_fourier_series, integer_q_series, exists_ad_nilpotent_eigenvector_of_row_pairings]
    rw [← Summable.tsum_finsetSum (fun i _ => summable_div_nat_mul_pow (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have h_loc_5629 : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [h_loc_5629, ← Finset.mul_sum, h_loc_24468, h_arg_11927]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [h_arg_11927, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [integral_fourier_series, integer_q_series]
  refine tsum_congr fun m => ?_
  simp only [h_arg_11927, dvd_mul_right, ite_true, ← h_loc_7383]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end Corollaries_1
