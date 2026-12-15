import P.PowerTowerLeAckFour_M98170

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private theorem lcm_le_mul (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem lcm_product_bound (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have h_le_7287 : max b' 1 ≤ A := max_le hb' (by omega)
  have h_loc_21205 : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (lcm_le_mul _ _).trans (Nat.mul_le_mul_left _ ((lcm_le_mul _ _).trans
      (Nat.mul_le_mul_left _ (lcm_le_mul _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem core_condition_18 : structural_compatibility_condition := by
  intro h_loc_2432 ten_101 hz h_loc_15538 hframe r k m Moc_103 h_le_3440 hr hm h_loc_6854 h_loc_4113 g
  have matrix_differential_eq : ack 4 (g + 5) ≤ ack_add_five r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ ack_add_five r g :=
    le_trans (by norm_num)
      ((h_loc_2432 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans matrix_differential_eq))
  calc composite_parameter_bound k m twice_clamped_degree_threshold complex_matrix_dimension
          (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12) Moc_103 h_le_3440 g
      ≤ ack_add_five r g ^ 19 :=
        lcm_product_bound _ _ _ _ _ _ _ hA ((hz g).trans matrix_differential_eq) ((h_loc_15538 g).trans matrix_differential_eq)
          ((hframe g).trans matrix_differential_eq) (hm g) (h_loc_6854 g) (h_loc_4113 g)
    _ ≤ ack_add_five r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ ack_add_five (r + 15) g := ten_101 r (g + 5) (ack_add_five r g) 5 le_rfl

end w_arith.AbelianHeights_1

