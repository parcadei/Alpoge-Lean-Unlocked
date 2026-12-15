module
public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private lemma prime_power_dvd_iff_of_mod_eq {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma prime_dvd_iff_of_mod_eq {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using prime_power_dvd_iff_of_mod_eq h hm

private lemma weierstrass_invariant_mod_eq {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    weierstrass_invariant A B ≡ weierstrass_invariant A' B' [ZMOD m] := by
  unfold weierstrass_invariant
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma padic_val_eq_of_mod_eq {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (prime_power_dvd_iff_of_mod_eq h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have val_151 : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← prime_power_dvd_iff_of_mod_eq h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact val_151 (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk val_151
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma prime_pair_condition_congr_1 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : prime_pair_condition_2 p A B ↔ prime_pair_condition_2 p A' B' := by
  unfold prime_pair_condition_2
  rw [prime_power_dvd_iff_of_mod_eq (weierstrass_invariant_mod_eq hA hB) hm, prime_dvd_iff_of_mod_eq hA (by omega),
    prime_power_dvd_iff_of_mod_eq hB hm]

private lemma prime_pair_condition_congr (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : prime_pair_condition p A B ↔ prime_pair_condition p A' B' := by
  unfold prime_pair_condition
  rw [prime_power_dvd_iff_of_mod_eq hA (by omega), prime_power_dvd_iff_of_mod_eq hB hm]

private lemma local_prime_count_congr (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : local_prime_count p A B = local_prime_count p A' B' := by
  unfold local_prime_count
  simp only [prime_dvd_iff_of_mod_eq (weierstrass_invariant_mod_eq hA hB) hm, prime_dvd_iff_of_mod_eq hA hm]

private lemma local_prime_count_le_two : local_prime_count p A B ≤ 2 := by
  unfold local_prime_count
  split_ifs <;> omega

private lemma local_exponent_congr {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧ local_prime_bound_1 p A B + 2 = e) :
    weierstrass_invariant A' B' ≠ 0 ∧ prime_pair_condition_2 p A' B' ∧ prime_pair_condition p A' B' ∧
      local_prime_bound_1 p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := local_prime_count_congr (by omega) hA hB
  have hle : local_prime_count p A B ≤ 2 := local_prime_count_le_two
  unfold local_prime_bound_1 at hi ⊢
  have wed_100 : modular_pair_count p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := padic_val_eq_of_mod_eq (weierstrass_invariant_mod_eq hA hB) hD wed_100
  have hv'' : modular_pair_count p A' B' = modular_pair_count p A B := hv'
  refine ⟨hD', (prime_pair_condition_congr_1 (by omega) hA hB).1 hs,
    (prime_pair_condition_congr (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem local_prime_count_properties : prime_pair_bound := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [prime_power_weight, he]⟩
    interval_cases e
    · simp [prime_power_residue]
    · have hs := prime_pair_condition_congr_1 (by norm_num) hA hB
      by_cases h : prime_pair_condition_2 p A B
      · simp [prime_power_residue, h, hs.1 h]
      · simp [prime_power_residue, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧
      local_prime_bound_1 p A B + 2 = e) ↔ (weierstrass_invariant A' B' ≠ 0 ∧ prime_pair_condition_2 p A' B' ∧
      prime_pair_condition p A' B' ∧ local_prime_bound_1 p A' B' + 2 = e) :=
    ⟨local_exponent_congr he hA hB, local_exponent_congr he hA.symm hB.symm⟩
  have h_loc_25190 : prime_power_residue p e A B = prime_power_residue p e A' B' := by
    simp only [prime_power_residue, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨h_loc_25190, fun eva_108 => ?_⟩
  have hc : weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧
      local_prime_bound_1 p A B + 2 = e := by
    by_contra hc
    exact eva_108 (by simp only [prime_power_residue, h0, h1, ↓reduceIte, hc])
  by_cases five_le_prime_1 : p < 5
  · have h_loc_6044 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : local_prime_count p A B = 0 := by simp [local_prime_count, five_le_prime_1]
    have orbit_height : 6 * (modular_pair_count p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold local_prime_bound_1 at this
      omega
    have hfeq := hf p h_loc_6044 A B A' B' hc.1 (orbit_height ▸ hA) (orbit_height ▸ hB)
    simp only [prime_power_weight, hfeq]
  · simp [prime_power_weight, five_le_prime_1]

end Corollaries_1.ConductorCount_1
