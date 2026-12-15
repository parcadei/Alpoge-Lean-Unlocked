module
public import P.HasModularExpansion_M72242

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime]

private theorem prime_parameter_is_primitive_root : IsPrimitiveRoot (prime_complex_parameter p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [prime_complex_parameter, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem prime_parameter_mem_subring : prime_complex_parameter p ∈ prime_complex_subring p := by
  unfold prime_complex_subring prime_complex_parameter
  exact Subring.subset_closure rfl

private theorem primitive_root_mem_prime_complex_subring {μ : ℂ} (hμ : IsPrimitiveRoot μ p) :
    μ ∈ prime_complex_subring p := by
  obtain ⟨i, -, rfl⟩ := prime_parameter_is_primitive_root.eq_pow_of_pow_eq_one hμ.pow_eq_one
  exact Subring.pow_mem _ prime_parameter_mem_subring i

private theorem inv_pow_mem_prime_complex_subring (m : ℕ) : (prime_complex_parameter p ^ m)⁻¹ ∈ prime_complex_subring p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos
  rw [inv_eq_of_mul_eq_one_right (b := prime_complex_parameter p ^ (p * m - m))]
  · exact Subring.pow_mem _ prime_parameter_mem_subring _
  · rw [pow_mul_pow_sub _ hle, pow_mul, prime_parameter_is_primitive_root.pow_eq_one, one_pow]

private theorem exists_primitive_order_of_inverse {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) (h1 : (v 1).val = 0) :
    IsPrimitiveRoot (prime_complex_parameter p ^ (v 0).val)⁻¹ p := by
  have hp := (Fact.out : p.Prime)
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply wed_100
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hcop : (v 0).val.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun hd => hm (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))
  exact (prime_parameter_is_primitive_root.pow_of_coprime _ hcop).inv

private theorem prime_mul_root_div_sq_mem {w : ℂ} (hw : IsPrimitiveRoot w p) (hp2 : p ≠ 2) :
    (p : ℂ) * (w / (1 - w) ^ 2) ∈ prime_complex_subring p := by
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one hp.one_lt).symm
  have exists_norm_reduction : IsPrimitiveRoot (w ^ 2) p :=
    hw.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have eva_108 : w ^ 2 ≠ w := by
    intro h
    exact hw.ne_one hp.one_lt (mul_left_cancel₀ (hw.ne_zero hp.ne_zero) (by rw [← sq, h, mul_one]))
  have height_bound_prod : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    have h := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hw] at h
    simpa [Polynomial.eval_prod] using h
  have h_loc_23872 : w ∈ primitiveRoots p ℂ := (mem_primitiveRoots hpos).2 hw
  have h_mem_1596 : w ^ 2 ∈ (primitiveRoots p ℂ).erase w :=
    Finset.mem_erase.2 ⟨eva_108, (mem_primitiveRoots hpos).2 exists_norm_reduction⟩
  have hsplit : (p : ℂ) = (1 - w) * ((1 - w ^ 2) *
      ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ)) := by
    rw [← height_bound_prod, ← Finset.mul_prod_erase (primitiveRoots p ℂ) (fun μ => 1 - μ) h_loc_23872,
      ← Finset.mul_prod_erase ((primitiveRoots p ℂ).erase w) (fun μ => 1 - μ) h_mem_1596]
  have heq : (p : ℂ) * (w / (1 - w) ^ 2) =
      w * (1 + w) * ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ) := by
    rw [hsplit]
    field_simp
    ring
  rw [heq]
  refine Subring.mul_mem _ (Subring.mul_mem _ (primitive_root_mem_prime_complex_subring hw)
    (Subring.add_mem _ (Subring.one_mem _) (primitive_root_mem_prime_complex_subring hw))) ?_
  refine Subring.prod_mem _ fun μ hμ => Subring.sub_mem _ (Subring.one_mem _) ?_
  exact primitive_root_mem_prime_complex_subring
    ((mem_primitiveRoots hpos).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hμ)))

private theorem scaled_root_fraction_mem_prime_subring_1 {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (2 * p : ℂ) * (w / (1 - w) ^ 2) ∈ prime_complex_subring p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : (2 * ((2 : ℕ) : ℂ)) * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [mul_assoc]
    exact Subring.mul_mem _ (by exact_mod_cast natCast_mem (prime_complex_subring p) 2)
      (prime_mul_root_div_sq_mem hw hp2)

private theorem scaled_root_fraction_mem_prime_subring {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ prime_complex_subring p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : ((2 : ℕ) : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [sq, mul_assoc]
    exact Subring.mul_mem _ (natCast_mem (prime_complex_subring p) p) (prime_mul_root_div_sq_mem hw hp2)

omit [Fact p.Prime] in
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

theorem scaled_residue_pair_coeff_mem (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (residue_pair_series p v) ∈ prime_complex_subring p := by
  unfold residue_pair_series
  have hk : (12 * p : ℂ) ∈ prime_complex_subring p := by
    exact_mod_cast natCast_mem (prime_complex_subring p) (12 * p)
  refine mul_mem_of_sub_mem_of_mul_mem hk
    (residue_coeff_sub_constant_mem (v 1).val N (inv_pow_mem_prime_complex_subring (v 0).val) (parameter_pow_inv_inv_mem (v 0).val)) ?_
  split_ifs with hN ha
  · have e : (12 * p : ℂ) * (1 / 12 + (prime_complex_parameter p ^ (v 0).val)⁻¹ /
        (1 - (prime_complex_parameter p ^ (v 0).val)⁻¹) ^ 2) = p + 6 * ((2 * p : ℂ) *
        ((prime_complex_parameter p ^ (v 0).val)⁻¹ / (1 - (prime_complex_parameter p ^ (v 0).val)⁻¹) ^ 2)) := by ring
    rw [e]
    exact Subring.add_mem _ (natCast_mem (prime_complex_subring p) p) (Subring.mul_mem _
      (by exact_mod_cast natCast_mem (prime_complex_subring p) 6)
      (scaled_root_fraction_mem_prime_subring_1 (exists_primitive_order_of_inverse wed_100 ha)))
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (prime_complex_subring p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem scaled_coeff_residue_pair_sub_mem {k : ℂ} (hk : k ∈ prime_complex_subring p)
    (h_loc_23654 : ∀ w : ℂ, IsPrimitiveRoot w p → k * (w / (1 - w) ^ 2) ∈ prime_complex_subring p)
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
      exact h_loc_23654 _ (exists_primitive_order_of_inverse wed_100 h1)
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

theorem prime_sq_mul_coeff_residue_pair_sub_mem (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (residue_pair_series p a - residue_pair_series p b) ∈
      prime_complex_subring p :=
  scaled_coeff_residue_pair_sub_mem (Subring.pow_mem _ (natCast_mem (prime_complex_subring p) p) 2)
    (fun _ hw => scaled_root_fraction_mem_prime_subring hw) a b ha hb N

end Corollaries_1
