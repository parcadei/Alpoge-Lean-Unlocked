import P.Jump_M80674

section

namespace w_arith.V.EffectiveForm_1
variable {G G' : ℕ → ℕ}

namespace Num_100

theorem mat_101 (h : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (y := 2) le_rfl (by omega))

end Num_100

end w_arith.V.EffectiveForm_1
