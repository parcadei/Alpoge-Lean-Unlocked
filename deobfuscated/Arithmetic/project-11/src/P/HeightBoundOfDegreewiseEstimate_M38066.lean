import P.AbcNaturalInequalityOfTower_M12451

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open PrimeSumEstimates

structure rooted_direction_relation (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace rooted_direction_relation
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : rooted_direction_relation X e a) (he : e ≤ e') : rooted_direction_relation X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem hei_100 (h : rooted_direction_relation X e a) (hb : b ≤ a) : rooted_direction_relation X e b := ⟨hb.trans h.le⟩
theorem mul (h : rooted_direction_relation X e a) (h' : rooted_direction_relation X e' b) : rooted_direction_relation X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : rooted_direction_relation X e a) (b : ℕ) : rooted_direction_relation X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : rooted_direction_relation X e a) (h' : rooted_direction_relation X e b) : rooted_direction_relation X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem resolution_step_of_smooth (hX : 2 ≤ X) (h : rooted_direction_relation X e a) : rooted_direction_relation X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : rooted_direction_relation X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end rooted_direction_relation

variable {X d : ℕ}

theorem filtered_model_lift (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    rooted_direction_relation X 22 (2 ^ local_log_prime_level_bound (50 * d * 2) ^ 2) := by
  have h_le_6153 : 30 ≤ X := by omega
  have h₁ : local_log_prime_level_bound (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold local_log_prime_level_bound
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : rooted_direction_relation X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (rooted_direction_relation.const (a := 2 ^ 26) h_le_6153 6 (by norm_num))).hei_100 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem filtered_model_lift_prime_power (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : rooted_direction_relation X 4608 E) :
    rooted_direction_relation X (1860000 * d) (prime_power_bound_1 (50 * d) 2 E) := by
  have h_le_6153 : 30 ≤ X := by omega
  have hc := filtered_model_lift hd hX
  have hc' : rooted_direction_relation X 22 (local_log_prime_level_bound (50 * d * 2) ^ 2) := hc.hei_100 Nat.lt_two_pow_self.le
  have hb : rooted_direction_relation X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold prime_power_bound_1
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((rooted_direction_relation.const (a := 4) h_le_6153 1 (by norm_num)).mul (hc.pow _)).mul
    (((((rooted_direction_relation.const (a := 128 * 2 ^ 3) h_le_6153 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end ExplicitBounds_1.ArithmeticCoordinates
