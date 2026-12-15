module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace com_125.Field.Quantitative_1.PrimeIndexSet

theorem finite_prime_shift_estimate {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {infinite_place_bounds_1 a m ℓ β T η K z lq d ce extension_set_of_finset ana_102 int_104 height_one_prime_weight X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_le_3233 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ infinite_place_bounds_1) (ha : 0 < a) (hβ : 0 < β) (h_mem_1336 : β ≤ a)
    (h_le_4108 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (h_loc_20222 : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (h_mem_1331 : η * m ≤ 1) (hK : 0 ≤ K) (h_loc_12435 : K * η ≤ 2 * ℓ) (h_loc_8439 : 0 ≤ z) (h_le_1494 : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (h_lt_1202 : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (h_loc_15926 : 0 ≤ extension_set_of_finset) (extension_size_le : extension_set_of_finset ≤ ℓ)
    (h_ne_zero_58 : 0 ≤ height_one_prime_weight) (h_ne_zero_180 : height_one_prime_weight ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : ana_102 ≤ ∑ α, r α * a * (height_one_prime_weight + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (h_loc_16078 : int_104 ≤ k * a * ℓ ^ c)
    (hlo_102 : (∑ α, r α) * infinite_place_bounds_1 * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      ana_102 + int_104 - (1 - η) * height_one_prime_weight * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * height_one_prime_weight + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans h_le_3233
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have adj_101 : 0 < T := by linarith only [hm, h_le_4108]
  have hT' : T ≠ 0 := adj_101.ne'
  have h_ne_zero_134 : 0 < ℓ := by linarith only [hℓ]
  have h_le_945 : 0 ≤ ℓ := h_ne_zero_134.le
  have h_le_7570 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_loc_2990 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (h_loc_20222 Q).1 (h_loc_2990 Q)
  have ten_101 : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [ten_101]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ h_le_7570 (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_le_1581 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlt_200 : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have h_le_689 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_19549 : ∑ α, r α * a * (height_one_prime_weight + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * height_one_prime_weight * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_loc_20262 : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set BasePointFreeForms := ∑ α, r α with h_loc_15499
  set h_loc_5050 := ∑ α, r α * n α with h_arg_690
  set h_loc_21276 := ∑ α, hi α with h_arg_2927
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with h_arg_12189
  have h_lt_1339 : 0 < BasePointFreeForms := by linarith only [hsr, h_lt_380]
  have h_loc_8506 : 0 < infinite_place_bounds_1 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have h_ne_zero_861 : 0 < BasePointFreeForms * infinite_place_bounds_1 * a := mul_pos (mul_pos h_lt_1339 h_loc_8506) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (BasePointFreeForms * infinite_place_bounds_1 * a) := by
    have h1 : m ≤ u * infinite_place_bounds_1 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_lt_380.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * BasePointFreeForms)
      (mul_pos hu0 h_loc_8506).le
    have spe_100 : (k : ℝ) * m ≤ 2 * BasePointFreeForms * (u * infinite_place_bounds_1) := by linarith only [e1, e2]
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right spe_100 ha.le
    linarith only [finite_prime_condition_of_max_valuation_diff]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨form_nonneg_of_mem, hn1⟩ := hn α
    obtain ⟨h_loc_1940, number_field_polynomial_4⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, rea_104⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 number_field_polynomial_4 h_loc_1940 (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have h_loc_9356 : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le adj_101.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rea_104 ha.le) adj_101.le
      linarith only [h, e, e2]
    have matrix_submodule_bound_combined : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h_lt_955 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg h_lt_955 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 h_lt_955) h_loc_12435 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos h_ne_zero_134 ha; linarith only [this]) hq.le) h_mem_1331
      linarith only [h1, e, h2]
    have spe_100 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [h_loc_9356, t2, matrix_submodule_bound_combined, spe_100]
  have h_mem_504 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_ne_zero_1073 : 0 ≤ (k : ℝ) * a := (mul_pos h_lt_380 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_ne_zero_1073 (by linarith only [hc0, h_ne_zero_134, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_ne_zero_1073]) adj_101.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg h_le_945 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [h_le_1494, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos h_ne_zero_134 2)).le
  have h_loc_3732 : extension_set_of_finset ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ h_loc_15926 extension_size_le 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) h_le_945
    have h2 := pow_nonneg h_le_945 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨h_arg_2734, h_arg_131⟩ := hhi α
    have h_mem_1528 : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * extension_set_of_finset ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_loc_3732]) h_mem_1528) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) h_mem_1528)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * extension_set_of_finset ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) h_mem_1331
      linarith only [h, e, h2]
    have matrix_submodule_bound_combined : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) h_le_945
      have h := mul_le_mul_of_nonneg_left h_arg_131 h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have spe_100 : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, matrix_submodule_bound_combined, spe_100]
  have h_le_6141 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos h_lt_380 hβ; linarith only [this]) adj_101.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos h_lt_380 ha).le hB0))
      _ = _ := by field_simp <;> ring
  have h_loc_8631 : (k : ℝ) * (10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * height_one_prime_weight + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have h_diff : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * extension_set_of_finset ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_loc_3732]) h_diff) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) h_diff)
    have h2 := mul_le_mul h1 h_ne_zero_180 h_ne_zero_58
      (mul_nonneg (mul_nonneg (by positivity) h_diff) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * height_one_prime_weight =
        10 ^ 4 * extension_set_of_finset ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * height_one_prime_weight := by ring
    have h3 : 10 ^ 4 * extension_set_of_finset ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * height_one_prime_weight + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, h_mem_1336]
    have := mul_le_mul_of_nonneg_left h3 h_lt_380.le
    linarith only [this]
  have h_le_5972 : ana_102 + int_104 - (1 - η) * height_one_prime_weight * ∑ α, (r α * a - hi α) ≤
      4 * (BasePointFreeForms * infinite_place_bounds_1 * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [h_loc_20262]
    have h_mem_1700 : η * height_one_prime_weight ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h_ne_zero_180 hη
      have h2 := mul_le_mul_of_nonneg_right h_mem_1331 (sq_nonneg ℓ)
      linarith only [h, h2]
    have h_le_7825 : a * BasePointFreeForms ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left h_le_1581 ha.le; linarith only [this]
    have ist_101 : η * height_one_prime_weight * (a * BasePointFreeForms) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul h_mem_1700 h_le_7825 (mul_nonneg ha.le h_lt_1339.le) (sq_nonneg ℓ)
    have ite_101 : (1 - η) * height_one_prime_weight * h_loc_21276 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul h_ne_zero_180 h_le_689 hlt_200 (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (height_one_prime_weight * h_loc_21276) := mul_nonneg hη (mul_nonneg h_ne_zero_58 hlt_200)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg h_lt_1202 (by linarith only [hd])
    have h_loc_3709 : lq / d ≤ 2 * ℓ := (div_le_self h_lt_1202 hd).trans hlq
    have ite_102 : a * (lq / d) * h_loc_5050 + a * (lq / d) * BasePointFreeForms ≤
        4 * (BasePointFreeForms * infinite_place_bounds_1 * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : h_loc_5050 + BasePointFreeForms ≤ 4 * BasePointFreeForms * infinite_place_bounds_1 + k * u + 2 * k := by linarith only [hnr, h_le_1581]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right h_loc_3709 (mul_nonneg (mul_pos h_lt_380 ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have fou_104 : a * (2 * ce + 3) * ℓ * BasePointFreeForms ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left h_le_1581 (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) h_le_945)
    linarith only [hDA, h_loc_19549, h_loc_16078, ist_101, ite_101, ite_102, fou_104]
  have integral_finset : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ : ∃ card_common_zeros_le_of_not_dvd : ℝ, card_common_zeros_le_of_not_dvd = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← finite_group_eq]
  have h_loc_12429 : (c : ℝ) + ce + 1 ≤ card_common_zeros_le_of_not_dvd := by rw [finite_group_eq]; nlinarith only [integral_finset]
  have h_loc_18807 : (c : ℝ) ≤ card_common_zeros_le_of_not_dvd := by linarith only [h_loc_12429, hce]
  have h_le_1701 : ce ≤ card_common_zeros_le_of_not_dvd := by linarith only [h_loc_12429, hc0]
  have h_loc_1388 : (1 : ℝ) ≤ card_common_zeros_le_of_not_dvd := by linarith only [h_loc_12429, hc0, hce]
  have h_loc_18715 : (c : ℝ) * ce ≤ card_common_zeros_le_of_not_dvd := by
    rw [finite_group_eq, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [integral_finset])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ h_le_7570 (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_7570 (by norm_num)
  have transpose_mul_form_eq_form_mul : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_7570 (by norm_num)
  have closed_pair_orbit_bound : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_7570 (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ h_le_7570
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ card_common_zeros_le_of_not_dvd → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [h_loc_1388])) hW hw'
        (mul_nonneg (by linarith only [h_loc_1388]) hu0.le)⟩
  have exists_square_decomposition_of_quartic := pow_nonneg h_le_945 2
  obtain ⟨analytic_independence_condition_9, matrix_independence_2⟩ := key 1 1 1 zero_le_one h_loc_1388 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_arg_7739, h_arg_1123⟩ := key c 1 1 hc0 h_loc_18807 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_arg_12472, h_arg_7441⟩ := key ce 1 ℓ hce h_le_1701 zero_le_one hu1 h_le_945 p1
  obtain ⟨h_arg_5544, h_arg_6979⟩ := key c 1 ℓ hc0 h_loc_18807 zero_le_one hu1 h_le_945 p1
  obtain ⟨h_arg_10918, h_arg_4497⟩ := key 1 1 ℓ zero_le_one h_loc_1388 zero_le_one hu1 h_le_945 p1
  obtain ⟨h_arg_7387, h_arg_14746⟩ := key 1 1 (ℓ ^ 2) zero_le_one h_loc_1388 zero_le_one hu1 exists_square_decomposition_of_quartic p2
  obtain ⟨h_arg_10223, h_arg_7548⟩ := key 1 u ℓ zero_le_one h_loc_1388 hu0.le le_rfl h_le_945 p1
  obtain ⟨h_arg_10571, h_arg_8251⟩ := key 1 u 1 zero_le_one h_loc_1388 hu0.le le_rfl zero_le_one p0
  obtain ⟨h_arg_10077, h_arg_10460⟩ := key 1 1 (ℓ ^ 4) zero_le_one h_loc_1388 zero_le_one hu1 (pow_nonneg h_le_945 4) transpose_mul_form_eq_form_mul
  obtain ⟨h_arg_7890, h_arg_625⟩ := key 1 1 (ℓ ^ 5) zero_le_one h_loc_1388 zero_le_one hu1 (pow_nonneg h_le_945 5) closed_pair_orbit_bound
  obtain ⟨h_arg_13679, h_arg_14641⟩ := key 1 1 (ℓ ^ 6) zero_le_one h_loc_1388 zero_le_one hu1 (pow_nonneg h_le_945 6) le_rfl
  obtain ⟨h_arg_2564, h_arg_3491⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) h_loc_18715 zero_le_one hu1 exists_square_decomposition_of_quartic p2
  obtain ⟨h_arg_6907, h_arg_4387⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) h_loc_18715 zero_le_one hu1 h_le_945 p1
  obtain ⟨h_arg_12995, h_arg_2398⟩ := key c 1 (ℓ ^ 2) hc0 h_loc_18807 zero_le_one hu1 exists_square_decomposition_of_quartic p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [analytic_independence_condition_9, h_arg_7739, h_arg_12472, h_arg_5544, h_arg_10918, h_arg_7387, h_arg_10223, h_arg_10571, h_arg_10077, h_arg_7890, h_arg_13679, h_arg_2564, h_arg_6907, h_arg_12995]
  have h_loc_19122 : P ≤ 2 * 10 ^ 5 * (card_common_zeros_le_of_not_dvd * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [analytic_independence_condition_9, h_arg_7739, h_arg_12472, h_arg_5544, h_arg_10918, h_arg_7387, h_arg_10223, h_arg_10571, h_arg_10077, h_arg_7890, h_arg_13679, h_arg_2564, h_arg_6907, h_arg_12995,
      matrix_independence_2, h_arg_1123, h_arg_7441, h_arg_6979, h_arg_4497, h_arg_14746, h_arg_7548, h_arg_8251, h_arg_10460, h_arg_625, h_arg_14641, h_arg_3491, h_arg_4387, h_arg_2398]
  have h_finite_53 : BasePointFreeForms * infinite_place_bounds_1 * a * Sf ≤ 4 * (BasePointFreeForms * infinite_place_bounds_1 * a) * (lq / d) + k * a * P := by
    have residue_matrix_finset_property : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left h_mem_1336 h_lt_380.le
    rw [hP]
    linarith only [hlo_102, h_mem_504, h_le_6141, h_loc_8631, h_le_5972, residue_matrix_finset_property]
  have h_le_4648 : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ BasePointFreeForms * infinite_place_bounds_1 * a * (2 * u * P / m) := by
      rw [show BasePointFreeForms * infinite_place_bounds_1 * a * (2 * u * P / m) = 2 * u * (BasePointFreeForms * infinite_place_bounds_1 * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : BasePointFreeForms * infinite_place_bounds_1 * a * Sf ≤ BasePointFreeForms * infinite_place_bounds_1 * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [h_finite_53, h1]
    exact le_of_mul_le_mul_left h2 h_ne_zero_861
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * card_common_zeros_le_of_not_dvd * (u ^ 2 * ℓ ^ 8) := by
    have h_ne_zero_699 : 0 ≤ card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [h_loc_1388]) hu0.le) (pow_nonneg h_le_945 6)
    have h_le_4685 : card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 ≤ card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 * u := le_mul_of_one_le_right h_ne_zero_699 hu1
    have h_le_4208 : card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 * u ≤ card_common_zeros_le_of_not_dvd * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg h_ne_zero_699 hu0.le) (one_le_pow₀ h_le_7570)
    have height_linear_forms_le : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (card_common_zeros_le_of_not_dvd * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left h_loc_19122 (by linarith only [hu0])
    linarith only [height_linear_forms_le, h_le_4685, h_le_4208, h_arg_6979, h_ne_zero_699]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * card_common_zeros_le_of_not_dvd * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, h_le_4648, e1, e2, h3]

end com_125.Field.Quantitative_1.PrimeIndexSet
