module
public import P.LogFactorialUpperBound_M78044
public import P.RadicalLeFourPow_M81424
public import P.LeFactorialPadicValAddLog_M30681

@[expose] public section

namespace Corollaries_1

private theorem log_prod_factorial_le (t : ℝ) (c : ℕ)
    (hc : ∀ a, a ≤ c → Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * t) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ c) →
      Real.log ((l.map Nat.factorial).prod : ℝ) ≤ (padicValNat 2 (l.map Nat.factorial).prod : ℝ) * t
  | [], _ => by simp
  | a :: l, hl => by
    have ih := log_prod_factorial_le t c hc l fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hc a (hl a List.mem_cons_self)
    have hQ : (l.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hQ' : ((l.map Nat.factorial).prod : ℝ) ≠ 0 := by exact_mod_cast hQ
    have hA : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Real.log_mul hA hQ', padicValNat.mul (Nat.factorial_ne_zero a) hQ, Nat.cast_add]
    linarith

def factorial_cutoff : ℕ := 2 * (2 ^ 11000 + 4) ^ 2 + 4 ^ 50

private theorem desc_factorial_estimate_of_log_bound (B : ℕ) (hB : ∀ b : ℕ, B ≤ b → ∀ a : ℕ, a ≤ b →
      Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10))
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (h_loc_6888 : 2 * m < n)
    (dedekind_bound_of_eliminant : b + m ≤ n) (exh_100 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (height_bound_prod : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have h_le_4077 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h_le_2066 : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with h_loc_21268
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with homogeneous_pred
  have h_loc_13077 : Real.logb 2 n = lam := rfl
  rw [h_loc_13077] at exh_100
  have h_le_6593 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have h_loc_14055 : lam ≤ 3 / 2 * L := by
    rw [homogeneous_pred, div_le_iff₀ (by linarith)]; nlinarith
  have hk : (Nat.log 2 n : ℝ) ≤ lam := by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by lia)
    have := Real.log_le_log (by positivity) h1
    push_cast at this
    rw [Real.log_pow] at this
    rw [homogeneous_pred, le_div_iff₀ (by linarith)]; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set P := n.descFactorial m with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
  set K := padicValNat 2 P with hK
  have h_le_1590 : K ≤ m + Nat.log 2 n := padic_val_desc_factorial_le hmn
  have h_loc_5254 : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast h_le_1590
    linarith
  set c := max b (B + 4) with hc
  have h_loc_13642 : B ≤ c := by omega
  have hlo_110 : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have uniform_point_valuation_bound : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have h_le_2631 : 2 * Real.log 2 ≤ Real.log c := by
    rw [← h_le_4077]; exact Real.log_le_log (by norm_num) hlo_110
  have exc_101 : 0 ≤ t := by linarith
  have h_le_2284 : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) uniform_point_valuation_bound
    linarith
  have height_linear_forms_le : Real.log (P : ℝ) ≤ K * t := by
    have := log_prod_factorial_le t c (fun a ha => hB c h_loc_13642 a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [height_bound_prod] at this
  have hei_109 : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have h_loc_21736 : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast h_loc_6888
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) h_loc_21736
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div form_nonneg_of_mem.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans hei_109 (le_trans height_linear_forms_le (mul_le_mul_of_nonneg_right h_loc_5254 exc_101))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left h_le_2284 (by linarith)
  have h_loc_9908 : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) exc_101
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with h_le_1937 | h_le_1937
  ·
    have h_le_4959 : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [h_le_4959] at h_le_2631 ht
    push_cast at this h_le_2631 ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht h_le_2631
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← height_bound_prod]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have h_le_3292 : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := le_factorial_padic_val_add_log b
      lia
    have h_mem_1178 : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast h_le_3292
    have coefficient_norm_4 : 1 ≤ L := by linarith
    have h_loc_18130 : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right h_loc_14055 (by linarith)
    have h_loc_22077 : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have h_le_2234 : L ≤ L * L := le_mul_of_one_le_right (by linarith) coefficient_norm_4
    have h_loc_22744 : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have h_le_6555 : 8 ≤ s := by
      by_contra hlt
      have h_loc_9582 : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have h_loc_16624 : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact h_loc_22744
      have := Real.log_le_log analytic_polynomial_condition_of_special_linear h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right h_le_6555 hs0
    have h_loc_21357 : s * s = L := by rw [← hsL, sq]
    linarith

theorem factorial_product_desc_factorial_bound (n m b : ℕ) (l : List ℕ) (hn : factorial_cutoff ≤ n) (h_loc_6888 : 2 * m < n)
    (dedekind_bound_of_eliminant : b + m ≤ n) (exh_100 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (height_bound_prod : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact desc_factorial_estimate_of_log_bound (2 ^ 11000) (fun _ hc _ ha => log_factorial_le_two_adic_val_mul hc ha) n m b l hn h_loc_6888 dedekind_bound_of_eliminant exh_100
    hl hbl height_bound_prod

end Corollaries_1
