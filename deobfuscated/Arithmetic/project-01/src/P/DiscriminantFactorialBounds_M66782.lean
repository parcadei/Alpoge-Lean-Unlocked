import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1

private theorem two_pow_le_succ_factorial (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem nested_power_bound_1 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem discriminant_factorial_bounds (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem polynomial_size_product_bound_2 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem log_height_principle_holds : log_height_principle := by
  intro d n hd
  unfold recursive_bound_with_fourfold_iterate hei_104 w_arith.One.degree_cutoff log_height_bound_1
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hlo_173 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((two_pow_le_succ_factorial d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (discriminant_factorial_bounds d n).trans (by gcongr)
  exact polynomial_size_product_bound_2 d n _ _ _ _ hf hlo_173 (nested_power_bound_1 _ (by omega)) hB hC

end w_arith.FixedDegree_1
