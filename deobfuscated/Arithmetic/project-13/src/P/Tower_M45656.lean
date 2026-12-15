import P.ValuativeRankOneBounds_M81933
import P.WittInverseCoeffClearingCondition_M62833
import P.MatrixMeasureMulLe_M23272

namespace w_arith.FixedDegree_1.absolute_value_condition_of_polynomial_bounds.RankLevelSizeBounds

def Tow_100 (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem double_exp_mul_self (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem Tow_100.mono {z z' x : ℕ} (h : Tow_100 z x) (hz : z ≤ z') : Tow_100 z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem Tow_100.hei_100 {z x y : ℕ} (h : Tow_100 z x) (hy : y ≤ x) : Tow_100 z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem Tow_100.add {z a b : ℕ} (ha : Tow_100 z a) (hb : Tow_100 z b) : Tow_100 (z + 1) (a + b) := by
  unfold Tow_100 at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_mul_self          z

theorem Tow_100.mul {z a b : ℕ} (ha : Tow_100 z a) (hb : Tow_100 z b) : Tow_100 (z + 1) (a * b) := by
  unfold Tow_100 at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_mul_self          z

theorem Tow_100.pow {z a e w : ℕ} (ha : Tow_100 z a) (he : e + 2 ≤ 2 ^ w) : Tow_100 (z + w) (a ^ e) := by
  unfold Tow_100 at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem Tow_100.tow_100 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    Tow_100 z a := by
  unfold Tow_100
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem succ_le_two_pow_log_add_six (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem fou_103 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem two_101 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (succ_le_two_pow_log_add_six _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem twe_100 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem fac_101 {K k L s r shi_101 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : shi_101 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ shi_101 ∧ 80 * (K + 1) ^ 4 * shi_101 ≤ l ∧
      K * (10 * K + 15 + shi_101) + 1 ≤ l ∧ shi_101 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have h_loc_22585 := twe_100 hs
  have h_le_8180 : 40 * (K + 1) ^ 2 ≤ shi_101 := by omega
  have polynomial_extension : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have h_le_2396 : 80 * (K + 1) ^ 4 * shi_101 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * shi_101 = 80 * 1 * (K + 1) ^ 4 * 1 * shi_101 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101 := by    gcongr; all_goals omega
  clear hl
  have hlo_123 : 10 * K + 15 ≤ shi_101 := by nlinarith
  have h1 : K * (10 * K + 15 + shi_101) ≤ K * (2 * shi_101) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * shi_101) + 1 ≤ 80 * (K + 1) ^ 4 * shi_101 := by nlinarith
  have h3 : shi_101 ≤ (K + 1) ^ 4 * shi_101 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ shi_101 := by nlinarith
  refine ⟨h_loc_22585, by omega, h_le_8180, h_le_2396, by omega, by linarith, by linarith, by linarith⟩

theorem succ_sq_le_two_pow_double (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (succ_le_two_pow_log_add_six l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem aux_101 {K l W : ℕ} (h_le_477 : K ≤ l) (hlo_156 : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := succ_sq_le_two_pow_double l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem two_102 {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem shi_100 {K k L s shi_101 l : ℕ} (h_le_3510 : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : shi_101 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ shi_101 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have h_le_3971 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ two_101 hsK
  generalize hP : 2 ^ L = P at h_le_3510
  have coefficient_norm_4 : L + 1 ≤ P := hP ▸ succ_le_two_pow_log_add_six L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_le_4746 : shi_101 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * shi_101 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have abv_100 : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have continuous_matrix_eq : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have ten_101 : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (succ_le_two_pow_log_add_six K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ ten_101
    _ = 2 ^ shi_101 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem deg_101 {K k L s r shi_101 l D W T pri_110 : ℕ} (hk : 0 < k) (h_le_3510 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : shi_101 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + shi_101) + 1)
    (h_loc_22316 : pri_110 = K * (K * (10 * K + 15 + shi_101) + shi_101 + 5) + 3) :
    1 ≤ K ∧ shi_101 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - shi_101 - 4) + pri_110 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (pri_110 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ shi_101 := by
  obtain ⟨h_loc_22585, hK2, h_le_8180, h_le_2396, h_loc_4297, h_le_1393, h_le_7632, h_le_6659⟩ := fac_101 (L := L) hk hs hr hK hyA hl
  have h_le_477 : K ≤ l := by nlinarith only [h_le_7632, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := two_102 (by omega) hW
  refine ⟨by omega, h_le_1393, ?_, ?_, ?_, ?_, ?_, ?_,
    shi_100 h_le_3510 (by omega) hK2 h_loc_22585 hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * shi_101), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [h_loc_4297]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (succ_le_two_pow_log_add_six K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos h_le_7632
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (shi_101 + 4) := ⟨l - (shi_101 + 4), by omega⟩
    have hθ : l - shi_101 - 4 = l' := by omega
    have h_le_8202 : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + shi_101) + shi_101 + 5) h_le_8202
    rw [hT, hθ, h_loc_22316, hl']
    nlinarith only [this]
  · have h1 : pri_110 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * shi_101 := by rw [h_loc_22316]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (pri_110   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * shi_101)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have hlo_156 : 10 * K + 15 ≤ l := by
            nlinarith only [h_loc_4297, hK2, Nat.zero_le (K * K), Nat.zero_le (K * shi_101)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := fou_103 h_le_6659

theorem Tow_100.lev_100 {z z' a b : ℕ} (ha : Tow_100 z a) (hb : Tow_100 z' b) (hz : z' ≤ z) :
    Tow_100 (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem suc_100 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem add_103 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (polynomial_differentiation : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem aux_100 {K l D W Y : ℕ} (hK : 1 ≤ K) (matrix_submodule_geometry : D + 5 ≤ 2 ^ l)
    (polynomial_compatibility_6 : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := succ_le_two_pow_log_add_six K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have number_field_polynomial_4 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have double_block_equiv_1 : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left polynomial_compatibility_6 _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have specialize_rename_eq_aeval : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem lin_101 {K k L s shi_101 l : ℕ} (hk : 0 < k) (hyA : shi_101 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ hei_104 K k L s := by
  unfold hei_104
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have abv_100 : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have h_le_4746 : shi_101 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have h_le_4437 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * shi_101 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ h_le_4437 ⊢
  have h_le_477 : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) h_le_4437
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have h_loc_5254 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at h_le_477 hQR h_loc_5254 ⊢
  nlinarith only [h_le_477, hQR, h_loc_5254, hQ, h_le_4437]

theorem Tow_100.mat_101 {z z' a b : ℕ} (ha : Tow_100 z a) (hb : Tow_100 z' b) (hz : z' ≤ z) :
    Tow_100 (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem scaled_succ_sq_le_two_pow (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := succ_sq_le_two_pow_double l; norm_num; omega

theorem tower_1 {K k L s r shi_101 l D W ConvexEquivariantParametrization G2 coordinate_variable scaled_degree_difference_correction Y pol_113 : ℕ} (hk : 0 < k) (h_le_3510 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : shi_101 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (h_measurable_43 : ConvexEquivariantParametrization ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (differential_eq : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (h_le_6348 : coordinate_variable = s + r + D + W + (l + K * (10 * K + 15 + shi_101) + 1) + ConvexEquivariantParametrization + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (h_loc_20745 : scaled_degree_difference_correction = (coordinate_variable + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (constantH_1 : pol_113 = (scaled_degree_difference_correction + 2) ^ 100 + Y) :
    (pol_113 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ hei_104 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ hei_104 K k L s := by
  obtain ⟨-, hK2, -, -, h_loc_4297, -, h_le_7632, h_le_6659⟩ := fac_101 (L := L) hk hs hr hK hyA hl
  have h_le_477 : K ≤ l := by nlinarith only [h_le_7632, hK2]
  have hlo_156 : 10 * K + 15 ≤ l := by nlinarith
                                         only [h_loc_4297, hK2, Nat.zero_le (K * K), Nat.zero_le (K * shi_101)]
  have polynomial_compatibility_6 := aux_101 h_le_477 (by omega) hW
  have hWl := two_102 (by omega) hW
  have h_loc_3173 : 2 * l ≤ 2 ^ l := by
    have := fou_103 h_le_6659
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have matrix_submodule_geometry : D + 5 ≤ 2 ^ l := by omega
  have h_le_8808 : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have coordinate_height_bound_one : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (succ_le_two_pow_log_add_six z)
  have mem_103 : Tow_100 z W := Tow_100.tow_100 (X := 3 * l + 1) (by omega) (by omega) (coordinate_height_bound_one _ (by omega))
  have pri_107 : ∀ a, a ≤ W → Tow_100 z a := fun a ha => mem_103.hei_100 ha
  have t2 : Tow_100 z 2 := Tow_100.tow_100 (X := 1) (by norm_num) le_rfl (coordinate_height_bound_one 1 (by omega))
  have h_loc_20809 : Tow_100 z ConvexEquivariantParametrization := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have hle_108 : ConvexEquivariantParametrization ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc ConvexEquivariantParametrization ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            h_measurable_43.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have h_le_6454 : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have exc_100 : l + 2 ≤ 2 ^ (l + 1) := succ_le_two_pow_log_add_six (l + 1)
    refine Tow_100.tow_100 hle_108 (Nat.mul_pos (by omega) h_le_6454)
        (suc_100 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at h_le_6454 ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [h_le_6454]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ exc_100
  have hlo_113 : Tow_100 z G2 := by
    have hlo_146 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                         (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := add_103 (a := W + 2) (b := 2 ^ 2 ^ L) polynomial_compatibility_6 le_rfl (by omega) hlo_146
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have hle_102 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            differential_eq.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine Tow_100.tow_100 hle_102 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (suc_100 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (succ_le_two_pow_log_add_six (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have h_loc_7753 : Tow_100 z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left polynomial_compatibility_6 _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine Tow_100.tow_100 hb (Nat.mul_pos (by omega) (by omega))
        (suc_100 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := scaled_succ_sq_le_two_pow l
    nlinarith only [h1, h2]
  have h_loc_9090 : Tow_100 z (2 ^ 2 ^ L) :=
    Tow_100.tow_100 le_rfl Nat.one_le_two_pow (suc_100 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : Tow_100 (z + 8) coordinate_variable := by
    rw [h_le_6348]
    have := (((((((pri_107 s (by omega)).lev_100 (pri_107 r (by omega)) le_rfl).lev_100 (pri_107 D (by omega))
        (by omega)).lev_100
      mem_103 (by omega)).lev_100 (pri_107 (l + K * (10 * K + 15 + shi_101) + 1) (by omega)) (by omega)).lev_100 h_loc_20809
               (by omega)).lev_100 hlo_113 (by omega)).lev_100 h_loc_7753
      (by omega)
    exact (this.lev_100 h_loc_9090 (by omega)).mono (by omega)
  have h_loc_18584 : Tow_100 (z + 9) (coordinate_variable + 2) := tX.lev_100 t2 (by omega)
  have h_loc_17756 : Tow_100 (z + 9 + 5) ((coordinate_variable + 2) ^ 20) := h_loc_18584.pow (by norm_num)
  have t10 : Tow_100 z 10 := Tow_100.tow_100 (X := 4) (by norm_num) (by norm_num) (coordinate_height_bound_one 4 (by omega))
  have h_loc_10693 : Tow_100 z (2 ^ 2 ^ L + 1) := by
    refine Tow_100.tow_100 (X := 2 ^ L + 1) ?_ (by omega)
        (suc_100 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have tendsto_coeff_sum_smul : Tow_100 z (2 ^ l) := Tow_100.tow_100 le_rfl (by omega) (coordinate_height_bound_one l (by omega))
  have span_pow_le_derivation_filtration : Tow_100 (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (pri_107 _ (by omega))).mat_101 h_loc_10693 (by omega)).mat_101 mem_103 (by omega)
  have residue_difference_mem : Tow_100 (z + 17) scaled_degree_difference_correction := by
    rw [h_loc_20745]
    exact (((h_loc_17756.lev_100 span_pow_le_derivation_filtration (by omega)).lev_100 tendsto_coeff_sum_smul (by omega)).lev_100 tendsto_coeff_sum_smul (by omega)).mono (by omega)
  have h_loc_19644 : Tow_100 (z + 18 + 7) ((scaled_degree_difference_correction + 2) ^ 100) := (residue_difference_mem.lev_100 t2 (by omega)).pow (by norm_num)
  have h_le_854 : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := aux_100 (by omega) matrix_submodule_geometry polynomial_compatibility_6 hY
  have rin_100 : Tow_100 z Y := by
    refine Tow_100.tow_100 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (suc_100 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [h_le_477]
    have h2 := scaled_succ_sq_le_two_pow l
    nlinarith only [h1, h2, h_le_477]
  have transform_complex_function : Tow_100 (z + 26) pol_113 := by
    rw [constantH_1]; exact (h_loc_19644.lev_100 rin_100 (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h_le_854 _
  have hM := lin_101 hk hyA hl
  have h_le_8236 : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ hei_104 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (pol_113 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left transform_complex_function _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ hei_104 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_le_8236)

end w_arith.FixedDegree_1.absolute_value_condition_of_polynomial_bounds.RankLevelSizeBounds
