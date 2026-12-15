module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

private theorem eq_one_of_mul_dvd_self {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem dvd_mul_factor_of_dvd {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem finite_set_computability_1 : finite_computability_condition := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with h_arg_11927
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have h_loc_21574 : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have h_loc_208 : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have complex_linear_part_basis : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have antilinear_part_eq : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' h_loc_21574).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' h_loc_208).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, complex_linear_part_basis, antilinear_part_eq, ea', eb', ?_, ?_⟩
  · intro d h_le_1245 h_loc_15222 h_loc_8957 h_arg_4617
    apply eq_one_of_mul_dvd_self hg
    rw [h_arg_11927]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_factor_of_dvd complex_linear_part_basis h_le_1245) (dvd_mul_factor_of_dvd antilinear_part_eq h_loc_15222))
      (Nat.dvd_gcd (dvd_mul_factor_of_dvd ea' h_loc_8957) (dvd_mul_factor_of_dvd eb' h_arg_4617))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← complex_linear_part_basis, ← antilinear_part_eq, ← ea', ← eb']
    exact h

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
