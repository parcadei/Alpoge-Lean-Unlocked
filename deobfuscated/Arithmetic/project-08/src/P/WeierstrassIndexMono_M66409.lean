import P.IntegralCurveProperty_M39275

namespace w_arith.siegel_family_valued_extension_condition.dimension_one_bound

open Corollaries_1

def degree_budget_1 (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem auxiliary_power_estimate {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have h_loc_18930 : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem weierstrass_index_mono {m n : ℕ} (h : m ≤ n) : weierstrass_index m ≤ weierstrass_index n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem weierstrass_index_eq : curve_level_bound = weierstrass_index 2170 := rfl

theorem polynomial_bound_le_shifted_index {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ weierstrass_index 17)
    (hc : c ≤ weierstrass_index 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    weierstrass_degree_bound c 120 d (weierstrass_index E) D ≤ weierstrass_index (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have h_loc_7572 := weierstrass_index_mono (show 17 ≤ E by omega)
  have h_loc_108 : E ≤ weierstrass_index E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have h_loc_9582 : weierstrass_index (E + 8) = weierstrass_index E ^ 256 := by
    unfold weierstrass_index
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [h_loc_9582]
  exact auxiliary_power_estimate (weierstrass_index_eq.le.trans (weierstrass_index_mono hE)) (hK.trans h_loc_7572) (hc.trans h_loc_7572)
    (hd.trans h_loc_108) (le_trans (le_trans (by norm_num) hE) h_loc_108) (le_trans one_le_two (Nat.le_add_right _ _))

theorem bound_le_explicit_bound (d D : ℕ) : bound d D ≤ degree_budget_1 d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : weierstrass_degree_estimate d 99 = weierstrass_index (252500 * 2 ^ d) :=
    congrArg weierstrass_index (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact polynomial_bound_le_shifted_index (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem uniform_curve_bound_degree_budget : curve_bound_condition degree_budget_1 := fun F _ _ W p hΔ h_loc_15807 hp hB hD =>
  weierstrass_property_of_bound F W p hΔ h_loc_15807 hp ((bound_le_explicit_bound _ _).trans_lt hB) hD

end w_arith.siegel_family_valued_extension_condition.dimension_one_bound
