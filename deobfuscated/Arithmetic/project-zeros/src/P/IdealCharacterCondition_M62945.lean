import Mathlib
import P.CubicSplittingHeightData_M33870
import P.IdealCharacterOfGaloisCharacter_M68879

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem ideal_character_condition_2 (hm : m ≠ ⊥) [Finite (galois_index_type K M m)] (χ : galois_index_type K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (ideal_character_of_galois_character_1 hm χ).ideal_character_condition := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := exists_coprime_ideal_representative_1 x
  have h := hP I hI.1 hI.2
  change ideal_character_value χ I = 1 at h
  rw [ideal_character_value, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem character_prime_power_eq_ite (hm : m ≠ ⊥) [Finite (galois_index_type K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : galois_index_type K M m →* ℂˣ, (ideal_character_of_galois_character_1 hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ ideal_congruent K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (galois_index_type K M m) : ℂ) else 0 := by
  have := galois_index_is_cancel_mul K M m
  have ten_101 : ∀ (χ : galois_index_type K M m →* ℂˣ) (n : ℕ),
      ideal_character_value χ (v.asIdeal ^ n) = ideal_character_value χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, ideal_character_value_top]
    | succ n ih => rw [pow_succ, ideal_character_value_mul, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have wed_100 : v.asIdeal ≠ ⊥ := v.ne_bot
    have h_loc_4643 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at wed_100 ⊢
      exact pow_ne_zero k wed_100
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨h_loc_4643, hc.pow_left⟩
    have hs : ∀ χ : galois_index_type K M m →* ℂˣ,
        (ideal_character_of_galois_character_1 hm χ).toFun v.asIdeal ^ k = (χ (coprime_ideal_class h) : ℂ) := by
      intro χ
      change ideal_character_value χ v.asIdeal ^ k = _
      rw [← ten_101, ideal_character_value, dif_pos h]
    rw [finsum_congr hs, finsum_characters_eq_ite]
    have hiff : coprime_ideal_class (M := M) h = 1 ↔ ideal_congruent K M m (v.asIdeal ^ k) ⊤ := by
      rw [← coprime_ideal_class_of_extension (M := M) (m := m), coprime_class_mul]
    by_cases hr : ideal_congruent K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : galois_index_type K M m →* ℂˣ, (ideal_character_of_galois_character_1 hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change ideal_character_value χ v.asIdeal ^ k = 0
      rw [(ideal_character_value_eq_zero_iff χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
