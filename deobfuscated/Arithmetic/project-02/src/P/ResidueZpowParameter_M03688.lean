module
public import P.ResidueChangeOfVariable_M36473
public import P.AnalyticBidiscBound_M84782

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable {x : F} (hx : valuation_tuple_condition k x)
include hx

private theorem residue_zpow_parameter {y : F} (hy : y ≠ 0) (hd : rat_func_derivation k x y = 1) (b : PadicComplexValuation k F)
    (n : ℤ) : exists_surjective_residue_map_1 k x b (y ^ n) = if n = -1 then ((b.valuation_pow_degree_le_of_total_degree_le y : ℤ) : k) else 0 := by
  have uniform_points_of_torsion_orbit_sum : valuation_tuple_condition k y := (parameter_iff_derivation_ne_zero hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      exists_surjective_residue_map_1 k x b (y ^ n) = if n = -1 then ((b.valuation_pow_degree_le_of_total_degree_le y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← residue_log_derivative_eq_order hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have form_nonneg_of_mem : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with h_loc_5588
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact form_nonneg_of_mem hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have tan_101 : q ≠ 0 := by rintro rfl; exact form_nonneg_of_mem (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have h_loc_2973 : field_shift p x (y ^ n) = field_shift p y (y ^ n) := by
      have := field_shift_change_variable p hx uniform_points_of_torsion_orbit_sum (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have h_loc_21380 : field_shift p x (y ^ n) = y ^ (q - 1) := by
      rw [h_loc_2973, hsplit, field_shift_frobenius_mul p uniform_points_of_torsion_orbit_sum, field_shift_pow_pred p uniform_points_of_torsion_orbit_sum, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 tan_101
      nlinarith [hp.two_le]
    have tangent_size_one_of_height_axioms : q - 1 ≠ -1 := fun h => tan_101 (by omega)
    rw [← residue_shift_pow_prime p hx b, h_loc_21380, ih _ hlt (q - 1) rfl]
    simp only [tangent_size_one_of_height_axioms, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : rat_func_derivation k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have complex_function_pairing : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * rat_func_derivation k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [complex_function_pairing, residue_map_mul_constant hx, residue_derivative_eq_zero hx, mul_zero]

theorem residue_shifted_pole (c : k) (n : ℕ) (b : PadicComplexValuation k F) (hb : 0 < b.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c)) :
    exists_surjective_residue_map_1 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hb
  have hd : rat_func_derivation k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, rat_func_derivation_self_1 hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, residue_zpow_parameter hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem residue_zpow (n : ℤ) (b : PadicComplexValuation k F) (hb : b.valuation_pow_degree_le_of_total_degree_le x < 0) :
    exists_surjective_residue_map_1 k x b (x ^ n) = if n = -1 then ((b.valuation_pow_degree_le_of_total_degree_le x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hb
  exact residue_zpow_parameter hx hx0 (rat_func_derivation_self_1 hx) b n


end IntermediateFieldArithmetic
