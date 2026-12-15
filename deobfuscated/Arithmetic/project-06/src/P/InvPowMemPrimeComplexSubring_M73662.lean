module
public import P.PrimePowerFiberScaling_M78551
public import P.HasModularExpansion_M72242
public import P.TorsionCoordinateFourierExpansion_M29212

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact (1 < p)]

private theorem prime_parameter_is_primitive_root : IsPrimitiveRoot (prime_complex_parameter p) p := by
  have hp : p ≠ 0 := (prime_power_fiber_scaling_of_one_lt p).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [prime_complex_parameter, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem prime_parameter_mem_subring : prime_complex_parameter p ∈ prime_complex_subring p := by
  unfold prime_complex_subring prime_complex_parameter
  exact Subring.subset_closure rfl

private theorem primitive_root_mem_prime_complex_subring {μ : ℂ} {m : ℕ} (hμ : IsPrimitiveRoot μ m) (hm : m ∣ p) :
    μ ∈ prime_complex_subring p := by
  have h1 : μ ^ p = 1 := by
    obtain ⟨c, hc⟩ := hm
    rw [hc, pow_mul, hμ.pow_eq_one, one_pow]
  obtain ⟨i, -, rfl⟩ := prime_parameter_is_primitive_root.eq_pow_of_pow_eq_one h1
  exact Subring.pow_mem _ prime_parameter_mem_subring i

private theorem inv_pow_mem_prime_complex_subring (m : ℕ) : (prime_complex_parameter p ^ m)⁻¹ ∈ prime_complex_subring p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (prime_power_fiber_scaling_of_one_lt p).pos
  rw [inv_eq_of_mul_eq_one_right (b := prime_complex_parameter p ^ (p * m - m))]
  · exact Subring.pow_mem _ prime_parameter_mem_subring _
  · rw [pow_mul_pow_sub _ hle, pow_mul, prime_parameter_is_primitive_root.pow_eq_one, one_pow]

private theorem exists_primitive_order_of_inverse {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) (h1 : (v 1).val = 0) :
    ∃ m : ℕ, 1 < m ∧ m ∣ p ∧ IsPrimitiveRoot (prime_complex_parameter p ^ (v 0).val)⁻¹ m := by
  have hp0 : p ≠ 0 := (prime_power_fiber_scaling_of_one_lt p).ne_zero
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply wed_100
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hlt : (v 0).val < p := ZMod.val_lt _
  have hg : p.gcd (v 0).val ≠ 0 := Nat.gcd_ne_zero_left hp0
  have hprim := (prime_parameter_is_primitive_root (p := p)).pow_div_gcd (v 0).val hg
  refine ⟨p / p.gcd (v 0).val, ?_, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _), hprim.inv⟩
  have h_ne_zero_207 : p / p.gcd (v 0).val ≠ 0 := by
    intro h
    rcases Nat.div_eq_zero_iff.1 h with h | h
    · exact hg h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) (Nat.gcd_dvd_left _ _)) (not_le.2 h)
  have hne1 : p / p.gcd (v 0).val ≠ 1 := by
    intro h
    rw [h, IsPrimitiveRoot.one_right_iff] at hprim
    have hd := (prime_parameter_is_primitive_root (p := p)).pow_eq_one_iff_dvd (v 0).val |>.1 hprim
    exact hm (Nat.eq_zero_of_dvd_of_lt hd hlt)
  exact Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨h_ne_zero_207, hne1⟩

private theorem primitive_root_quotient_mem_subring {R : Subring ℂ} {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (hm : 2 < m) (hR : w ∈ R) : (m : ℂ) * (w / (1 - w) ^ 2) ∈ R := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one (by omega)).symm
  have h := (show IsPrimitiveRoot w ((j + 2) + 1) from hw).prod_one_sub_pow_eq_order
  rw [Finset.prod_range_succ, Finset.prod_range_succ'] at h
  have e : w ^ (j + 3) = 1 := hw.pow_eq_one
  set P := ∏ k ∈ Finset.range j, (1 - w ^ (k + 1 + 1)) with hP
  have key : ((j + 3 : ℕ) : ℂ) * (w / (1 - w) ^ 2) = -P := by
    rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hw1)]
    push_cast at h ⊢
    linear_combination (-w) * h - P * (1 - w) * e
  rw [key]
  exact R.neg_mem (R.prod_mem fun k _ => R.sub_mem R.one_mem (R.pow_mem hR _))

private theorem scaled_root_fraction_mem_subring {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (h1 : 1 < m) (hmp : m ∣ p) (hR : w ∈ prime_complex_subring p) :
    (12 * p : ℂ) * (w / (1 - w) ^ 2) ∈ prime_complex_subring p := by
  obtain ⟨c, hc⟩ := hmp
  rcases Nat.lt_or_ge 2 m with h2 | h2
  · have e : (12 * p : ℂ) * (w / (1 - w) ^ 2) = (12 * c : ℕ) * ((m : ℂ) * (w / (1 - w) ^ 2)) := by
      rw [hc]; push_cast; ring
    rw [e]
    exact Subring.mul_mem _ (natCast_mem _ _) (primitive_root_quotient_mem_subring hw h2 hR)
  · obtain rfl : m = 2 := by omega
    rw [hw.eq_neg_one_of_two_right]
    have e : (12 * p : ℂ) * (-1 / (1 - -1) ^ 2) = -((3 * p : ℕ) : ℂ) := by push_cast; ring
    rw [e]
    exact Subring.neg_mem _ (natCast_mem _ _)

private theorem scaled_root_fraction_mem_prime_subring {w : ℂ} {m : ℕ} (hw : IsPrimitiveRoot w m)
    (h1 : 1 < m) (hmp : m ∣ p) (hR : w ∈ prime_complex_subring p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ prime_complex_subring p := by
  obtain ⟨c, hc⟩ := hmp
  rcases Nat.lt_or_ge 2 m with h2 | h2
  · have e : (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) = (c * p : ℕ) * ((m : ℂ) * (w / (1 - w) ^ 2)) := by
      rw [hc]; push_cast; ring
    rw [e]
    exact Subring.mul_mem _ (natCast_mem _ _) (primitive_root_quotient_mem_subring hw h2 hR)
  · obtain rfl : m = 2 := by omega
    rw [hw.eq_neg_one_of_two_right]
    have e : (p : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -((c * c : ℕ) : ℂ) := by rw [hc]; push_cast; ring
    rw [e]
    exact Subring.neg_mem _ (natCast_mem _ _)

omit [Fact (1 < p)] in
private theorem residue_coeff_sub_constant_mem {R : Subring ℂ} (a N : ℕ) {w : ℂ} (hw : w ∈ R)
    (hw' : w⁻¹ ∈ R) :
    PowerSeries.coeff N (residue_power_series p a w) -
      (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) ∈ R := by
  simp only [residue_power_series, PowerSeries.coeff_mk]
  rw [add_assoc, add_sub_cancel_left]
  refine R.add_mem ?_ (R.sum_mem fun n _ => R.sum_mem fun k _ => R.mul_mem (natCast_mem R k) ?_)
  · split_ifs
    · exact R.mul_mem (natCast_mem R _) (R.pow_mem hw _)
    · exact R.zero_mem
  · have h2 : (2 : ℂ) ∈ R := by exact_mod_cast natCast_mem R 2
    refine R.sub_mem (R.add_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact R.pow_mem hw _ | exact R.pow_mem hw' _ | exact h2 | exact R.zero_mem

private theorem parameter_pow_inv_inv_mem (m : ℕ) : (prime_complex_parameter p ^ m)⁻¹⁻¹ ∈ prime_complex_subring p := by
  rw [inv_inv]
  exact Subring.pow_mem _ prime_parameter_mem_subring _

private theorem mul_mem_of_sub_mem_of_mul_mem {R : Subring ℂ} {k x c : ℂ} (hk : k ∈ R) (hx : x - c ∈ R)
    (hc : k * c ∈ R) : k * x ∈ R := by
  have e : k * x = k * (x - c) + k * c := by ring
  rw [e]
  exact R.add_mem (R.mul_mem hk hx) hc

theorem scaled_residue_pair_coeff_mem (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (residue_pair_series p v) ∈ prime_complex_subring p := by
  unfold residue_pair_series
  have hk : (12 * p : ℂ) ∈ prime_complex_subring p := by
    exact_mod_cast natCast_mem (prime_complex_subring p) (12 * p)
  refine mul_mem_of_sub_mem_of_mul_mem hk
    (residue_coeff_sub_constant_mem (v 1).val N (inv_pow_mem_prime_complex_subring (v 0).val) (parameter_pow_inv_inv_mem (v 0).val)) ?_
  split_ifs with hN ha
  · obtain ⟨m, hm1, hmp, hprim⟩ := exists_primitive_order_of_inverse wed_100 ha
    rw [mul_add]
    refine Subring.add_mem _ ?_ (scaled_root_fraction_mem_subring hprim hm1 hmp (inv_pow_mem_prime_complex_subring _))
    have e : (12 * p : ℂ) * (1 / 12) = p := by ring
    rw [e]
    exact natCast_mem (prime_complex_subring p) p
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (prime_complex_subring p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem scaled_coeff_residue_pair_sub_mem {k : ℂ} (hk : k ∈ prime_complex_subring p)
    (h_loc_23654 : ∀ (w : ℂ) (m : ℕ), IsPrimitiveRoot w m → 1 < m → m ∣ p → w ∈ prime_complex_subring p →
      k * (w / (1 - w) ^ 2) ∈ prime_complex_subring p)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    k * PowerSeries.coeff N (residue_pair_series p a - residue_pair_series p b) ∈ prime_complex_subring p := by
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 → k * (PowerSeries.coeff N (residue_pair_series p v) -
      (if N = 0 then 1 / 12 else 0)) ∈ prime_complex_subring p := by
    intro v wed_100
    unfold residue_pair_series
    have e : k * (PowerSeries.coeff N (residue_power_series p (v 1).val (prime_complex_parameter p ^ (v 0).val)⁻¹) -
        (if N = 0 then 1 / 12 else 0)) =
        k * (PowerSeries.coeff N (residue_power_series p (v 1).val (prime_complex_parameter p ^ (v 0).val)⁻¹) -
          (if N = 0 then 1 / 12 + (if (v 1).val = 0 then (prime_complex_parameter p ^ (v 0).val)⁻¹ /
            (1 - (prime_complex_parameter p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0)) +
        k * ((if N = 0 then 1 / 12 + (if (v 1).val = 0 then (prime_complex_parameter p ^ (v 0).val)⁻¹ /
            (1 - (prime_complex_parameter p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0) -
          (if N = 0 then 1 / 12 else 0)) := by ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ hk
      (residue_coeff_sub_constant_mem (v 1).val N (inv_pow_mem_prime_complex_subring (v 0).val) (parameter_pow_inv_inv_mem (v 0).val))) ?_
    split_ifs with hN h1
    · rw [add_sub_cancel_left]
      obtain ⟨m, hm1, hmp, hprim⟩ := exists_primitive_order_of_inverse wed_100 h1
      exact h_loc_23654 _ m hprim hm1 hmp (inv_pow_mem_prime_complex_subring _)
    · rw [add_zero, sub_self, mul_zero]
      exact Subring.zero_mem _
    · rw [sub_self, mul_zero]
      exact Subring.zero_mem _
  have e : k * PowerSeries.coeff N (residue_pair_series p a - residue_pair_series p b) =
      k * (PowerSeries.coeff N (residue_pair_series p a) - (if N = 0 then 1 / 12 else 0)) -
        k * (PowerSeries.coeff N (residue_pair_series p b) - (if N = 0 then 1 / 12 else 0)) := by
    rw [map_sub]
    ring
  rw [e]
  exact Subring.sub_mem _ (key a ha) (key b hb)

theorem prime_sq_mul_coeff_residue_pair_sub_mem (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (residue_pair_series p a - residue_pair_series p b) ∈
      prime_complex_subring p :=
  scaled_coeff_residue_pair_sub_mem (Subring.pow_mem _ (natCast_mem (prime_complex_subring p) p) 2)
    (fun _ _ hw hm1 hmp hR => scaled_root_fraction_mem_prime_subring hw hm1 hmp hR) a b ha hb N

end Corollaries_1.IterateUpperBound
