import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem ideal_condition_one_1 (m : Ideal (𝓞 K)) : ideal_element_condition_3 K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem ideal_element_condition_3.mul {a b : 𝓞 K} (ha : ideal_element_condition_3 K M m a) (hb : ideal_element_condition_3 K M m b) :
    ideal_element_condition_3 K M m (a * b) := by
  obtain ⟨ha0, harnack_imaginary_part, h_lt_942⟩ := ha
  obtain ⟨analytic_polynomial_condition_of_special_linear, hb1, h_lt_1018⟩ := hb
  refine ⟨mul_ne_zero ha0 analytic_polynomial_condition_of_special_linear, ?_, fun v wed_100 => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ harnack_imaginary_part) hb1
  · have := mul_pos (h_lt_942 v wed_100) (h_lt_1018 v wed_100)
    simpa [map_mul] using this

theorem ideal_congruent_refl (I : Ideal (𝓞 K)) : ideal_congruent K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, ideal_condition_one_1 m, ideal_condition_one_1 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem ideal_congruent_symm {I J : Ideal (𝓞 K)} (h : ideal_congruent K M m I J) : ideal_congruent K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_loc_24499, h_loc_13642, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, h_loc_13642, h_loc_24499, he.symm⟩

theorem ideal_congruent_trans {I J L : Ideal (𝓞 K)} (h₁ : ideal_congruent K M m I J)
    (h₂ : ideal_congruent K M m J L) : ideal_congruent K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_loc_24499, h_loc_13642, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_loc_19548, h_ne_zero_817, lie_bracket_eq_zero_of_ne⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, ideal_element_condition_3.mul ha hc, ideal_element_condition_3.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_loc_24499.mul_left h_loc_19548, h_loc_13642.mul_left h_ne_zero_817, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [lie_bracket_eq_zero_of_ne]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem ideal_congruent_mul {I J I' J' : Ideal (𝓞 K)} (h : ideal_congruent K M m I J)
    (h' : ideal_congruent K M m I' J') : ideal_congruent K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_loc_24499, h_loc_13642, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_loc_19548, h_ne_zero_817, lie_bracket_eq_zero_of_ne⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, ideal_element_condition_3.mul ha hc, ideal_element_condition_3.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_loc_24499.mul_left h_loc_19548, h_loc_13642.mul_left h_ne_zero_817, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, lie_bracket_eq_zero_of_ne]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem ideal_congruent_mul_cancel {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : ideal_congruent K M m (I * L) (J * L)) : ideal_congruent K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_loc_24499, h_loc_13642, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, h_loc_24499, h_loc_13642, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem mul_ne_bot_and_coprime {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 blo_104.1, hI.2.mul_left blo_104.2⟩

theorem top_ne_bot_and_coprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem span_ne_bot_and_coprime {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
